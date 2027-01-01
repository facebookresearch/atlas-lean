/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Ring.Action.Submonoid
import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.SmoothCochains
import MathlibExt.GroupTheory.PPrimaryModulesFinitePGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

/-!
# Simple modules over pro-`p` groups

Let `G` be a pro-`p` group: a compact, totally disconnected topological group all of whose quotients
by open normal subgroups are `p`-groups. Let `A` be a discrete `G`-module, that is, an abelian group
on which `G` acts by additive maps with open stabilizers.

* If every element of `A` has `p`-power order, then `A = 0` as soon as `0` is the only `G`-invariant
  element (`ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero`). Hence `A = 0` if and
  only if `A^G = 0` (`ProPGroup.subsingleton_iff_fixedPoints_eq_bot`).
* If moreover `A` is simple, that is, nonzero with no `G`-stable subgroups other than `0` and `A`,
  then `G` acts trivially on `A` and `A ≅ ℤ/pℤ`
  (`ProPGroup.smul_eq_self_and_nonempty_addEquiv_of_simple`). The same holds for every simple
  subquotient of `A` (`ProPGroup.smul_sub_mem_and_nonempty_addEquiv_of_simple_quotient`).
* If every element of `A` has `p`-power order and `A` is finite, then `A` has a composition series
  whose factors are all `ℤ/pℤ` with trivial action (`ProPGroup.exists_compositionSeries`).

For the first assertion, an element `a ≠ 0` is fixed by an open normal subgroup `U`. The finite
`p`-group `G/U` acts on the `U`-invariants `A^U ∋ a`, which have no nonzero `G/U`-invariant element,
contradicting `IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero` for `G/U`. For the second, a
nonzero invariant element of order `p` generates a `G`-stable subgroup, which is all of `A`. For
the third, a maximal chain in the finite lattice of `G`-stable subgroups has simple factors, to
which the second assertion applies.

## Main results

* `ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero`
* `ProPGroup.subsingleton_iff_fixedPoints_eq_bot`
* `ProPGroup.smul_eq_self_and_nonempty_addEquiv_of_simple`
* `ProPGroup.smul_sub_mem_and_nonempty_addEquiv_of_simple_quotient`
* `ProPGroup.exists_compositionSeries`
-/

@[expose] public section

namespace ProPGroup

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ZeroDimensionalSpace G]
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A]

-- The subgroup `A^U` of `U`-invariant elements, for a subgroup `U` of `G`.
private def fixedSub (U : Subgroup G) (A : Type*) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup A where
  carrier := {x | ∀ u ∈ U, u • x = x}
  add_mem' {x y} hx hy u hu := by rw [smul_add, hx u hu, hy u hu]
  zero_mem' u _ := smul_zero u
  neg_mem' {x} hx u hu := by rw [smul_neg, hx u hu]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G] in
private lemma smul_mem_fixedSub {U : Subgroup G} [hU : U.Normal] (g : G) {x : A}
    (hx : x ∈ fixedSub U A) : g • x ∈ fixedSub U A := by
  intro u hu
  have hc : g⁻¹ * u * g ∈ U := by
    simpa using hU.conj_mem u hu g⁻¹
  calc u • g • x = g • (g⁻¹ * u * g) • x := by
        rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = g • x := by rw [hx _ hc]

-- `G` acts on `A^U` by additive maps.
private def fixedSubHom (U : Subgroup G) [U.Normal] : G →* AddMonoid.End (fixedSub U A) where
  toFun g :=
    { toFun x := ⟨g • (x : A), smul_mem_fixedSub g x.2⟩
      map_zero' := Subtype.ext (smul_zero g)
      map_add' x y := Subtype.ext (smul_add g (x : A) y) }
  map_one' := by
    ext x
    exact one_smul G (x : A)
  map_mul' g h := by
    ext x
    exact mul_smul g h (x : A)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G] in
private lemma fixedSubHom_apply (U : Subgroup G) [U.Normal] (g : G) (x : fixedSub U A) :
    ((fixedSubHom U g x : fixedSub U A) : A) = g • (x : A) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G] in
private lemma le_ker_fixedSubHom (U : Subgroup G) [U.Normal] :
    U ≤ (fixedSubHom (A := A) U).ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  ext x
  exact x.2 u hu

-- The action of `G ⧸ U` on `A^U`.
private abbrev quotientAction (U : Subgroup G) [U.Normal] :
    DistribMulAction (G ⧸ U) (fixedSub U A) :=
  DistribMulAction.compHom (fixedSub U A) (QuotientGroup.lift U (fixedSubHom (A := A) U)
    (le_ker_fixedSubHom (A := A) U))

/-- **A `p`-primary discrete module over a pro-`p` group with no invariants is zero.** Let `G` be
a pro-`p` group, that is, a compact totally disconnected group whose quotients by open normal
subgroups are `p`-groups, and let `A` be a discrete `G`-module (the stabilizer of every element is
open) every element of which has `p`-power order. If `0` is the only `G`-invariant element of `A`,
then `A = 0`. -/
theorem discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hdisc : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G))
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : G, g • a = a) → a = 0) (a : A) : a = 0 := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hdisc a)
    (MulAction.mem_stabilizer_iff.2 (one_smul G a))
  let V : Subgroup G := (U : Subgroup G)
  have haV : a ∈ fixedSub V A := fun u hu => MulAction.mem_stabilizer_iff.1 (hU hu)
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V U.isOpen'
  let _ := quotientAction (A := A) V
  have hzero : ∀ y : fixedSub V A, y = 0 := by
    refine IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero (G := G ⧸ V) (hG U)
      (fun y => ?_) (fun y hy => ?_)
    · obtain ⟨n, hn⟩ := hprim (y : A)
      exact ⟨n, Subtype.ext hn⟩
    · apply Subtype.ext
      apply hfix (y : A)
      intro g
      have h := congrArg Subtype.val (hy (g : G ⧸ V))
      rw [show ((g : G ⧸ V) • y : fixedSub V A) = fixedSubHom V g y from rfl,
        fixedSubHom_apply] at h
      exact h
  exact congrArg Subtype.val (hzero ⟨a, haV⟩)

/-- **A `p`-primary discrete module over a pro-`p` group is zero exactly when its invariants are.**
Let `G` be a pro-`p` group, that is, a compact zero-dimensional topological group whose quotients by
open normal subgroups are `p`-groups, and let `A` be a discrete `G`-module (the stabilizer of every
element is open) every element of which has `p`-power order. Then `A = 0` if and only if the
subgroup `A^G` of `G`-invariant elements is `0`.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, Corollary (1.6.13), p. 71 (not read; unverified). -/
theorem subsingleton_iff_fixedPoints_eq_bot
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hdisc : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G))
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    Subsingleton A ↔ FixedPoints.addSubgroup G A = ⊥ := by
  refine ⟨fun _ => Subsingleton.elim _ _, fun h => ?_⟩
  have h0 := discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero hG hdisc hprim fun a ha =>
    (AddSubgroup.mem_bot).1 (h ▸ (FixedPoints.mem_addSubgroup G A a).2 ha)
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- **Simple `p`-primary discrete modules over a pro-`p` group are `ℤ/pℤ` with trivial action.**
Let `G` be a pro-`p` group and `A` a discrete `G`-module every element of which has `p`-power order.
If `A` is simple, that is, nonzero with no `G`-stable subgroups other than `0` and `A`, then `G`
acts trivially on `A` and `A ≃+ ZMod p`. -/
theorem smul_eq_self_and_nonempty_addEquiv_of_simple
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hdisc : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G))
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) [Nontrivial A]
    (hsimple : ∀ S : AddSubgroup A, (∀ g : G, ∀ x ∈ S, g • x ∈ S) → S = ⊥ ∨ S = ⊤) :
    (∀ (g : G) (a : A), g • a = a) ∧ Nonempty (A ≃+ ZMod p) := by
  classical
  -- a nonzero invariant element
  obtain ⟨a, hafix, ha0⟩ : ∃ a : A, (∀ g : G, g • a = a) ∧ a ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    exact hx (discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero hG hdisc hprim hno x)
  -- an invariant element of order `p`
  have hex : ∃ n, p ^ n • a = 0 := hprim a
  let n := Nat.find hex
  have hn : p ^ n • a = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    apply ha0
    simpa [h0] using hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
  set b := p ^ m • a with hb_def
  have hb0 : b ≠ 0 := Nat.find_min hex (by omega)
  have hpb : p • b = 0 := by
    rw [hb_def, smul_smul, ← pow_succ', ← hm, hn]
  have hbfix : ∀ g : G, g • b = b := fun g => by rw [hb_def, smul_comm, hafix g]
  -- the subgroup generated by `b` is `G`-stable, hence everything
  have hstable : ∀ g : G, ∀ x ∈ AddSubgroup.zmultiples b, g • x ∈ AddSubgroup.zmultiples b := by
    rintro g x ⟨k, rfl⟩
    exact ⟨k, by rw [smul_comm, hbfix g]⟩
  have htop : AddSubgroup.zmultiples b = ⊤ := by
    rcases hsimple _ hstable with h | h
    · exact absurd (AddSubgroup.zmultiples_eq_bot.1 h) hb0
    · exact h
  have hmem : ∀ x : A, x ∈ AddSubgroup.zmultiples b := fun x => htop ▸ AddSubgroup.mem_top x
  refine ⟨fun g x => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hmem x
    rw [smul_comm, hbfix g]
  · have hcard : Nat.card A = p := by
      rw [← AddSubgroup.card_top, ← htop, Nat.card_zmultiples, addOrderOf_eq_prime hpb hb0]
    exact ⟨((zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hcard)).symm.trans
      (ZMod.ringEquivCongr hcard).toAddEquiv)⟩

/-- **Simple subquotients of a `p`-primary discrete module over a pro-`p` group are `ℤ/pℤ` with
trivial action.** Let `G` be a pro-`p` group, that is, a compact zero-dimensional topological group
whose quotients by open normal subgroups are `p`-groups, and let `A` be a discrete `G`-module (the
stabilizer of every element is open) every element of which has `p`-power order. Let `S ⊂ T` be
distinct `G`-stable subgroups of `A` such that every `G`-stable subgroup `W` with `S ≤ W ≤ T` is `S`
or `T`. Then `G` acts trivially on `T / S`, that is, `g • x - x ∈ S` for all `g ∈ G` and `x ∈ T`,
and `T / S ≃+ ZMod p`. -/
theorem smul_sub_mem_and_nonempty_addEquiv_of_simple_quotient
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hdisc : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G))
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) {S T : AddSubgroup A}
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T) (hST : S < T)
    (hsimple : ∀ W : AddSubgroup A, (∀ g : G, ∀ x ∈ W, g • x ∈ W) → S ≤ W → W ≤ T →
      W = S ∨ W = T) :
    (∀ g : G, ∀ x ∈ T, g • x - x ∈ S) ∧ Nonempty ((T ⧸ S.addSubgroupOf T) ≃+ ZMod p) := by
  -- `G` acts on the abelian group `T / S`
  let _ := MathlibExt.AlgebraicGeometry.ProEtaleVanishing.subAction T hT
  let _ := MathlibExt.AlgebraicGeometry.ProEtaleVanishing.quotientAction
    (S.addSubgroupOf T) (fun g x hx => hS g x hx)
  have hmk (g : G) (x : T) : g • (x : T ⧸ S.addSubgroupOf T) = ((g • x : T) : _) := rfl
  have : Nontrivial (T ⧸ S.addSubgroupOf T) := by
    rw [QuotientAddGroup.nontrivial_iff, Ne, AddSubgroup.addSubgroupOf_eq_top]
    exact hST.not_ge
  have hdisc' (y : T ⧸ S.addSubgroupOf T) : IsOpen (MulAction.stabilizer G y : Set G) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G (x : A)) (fun g hg => ?_) (hdisc x)
    rw [MulAction.mem_stabilizer_iff, hmk]
    exact congrArg _ (Subtype.ext hg)
  have hprim' (y : T ⧸ S.addSubgroupOf T) : ∃ n : ℕ, p ^ n • y = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, hn⟩ := hprim x
    exact ⟨n, congrArg (QuotientAddGroup.mk' (S.addSubgroupOf T)) (Subtype.ext hn)⟩
  -- a stable subgroup `W` of `T / S` is zero or everything, as its preimage in `T` is `S` or `T`
  have hsimple' (W : AddSubgroup (T ⧸ S.addSubgroupOf T)) (hW : ∀ g : G, ∀ y ∈ W, g • y ∈ W) :
      W = ⊥ ∨ W = ⊤ := by
    let V := (W.comap (QuotientAddGroup.mk' _)).map T.subtype
    have hmem (x : T) : (x : A) ∈ V ↔ (x : T ⧸ S.addSubgroupOf T) ∈ W := by simp [V]
    have hV (g : G) (x : A) (hx : x ∈ V) : g • x ∈ V := by
      obtain ⟨x, hx, rfl⟩ := hx
      exact (hmem (g • x)).2 (hW g _ hx)
    have hSV : S ≤ V := fun x hx => by
      refine (hmem ⟨x, hST.le hx⟩).2 ?_
      rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hx)]
      exact W.zero_mem
    rcases hsimple V hV hSV (AddSubgroup.map_subtype_le _) with h | h
    · refine Or.inl ((AddSubgroup.eq_bot_iff_forall _).2 fun y hy => ?_)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (QuotientAddGroup.eq_zero_iff x).2 (h.le ((hmem x).2 hy))
    · refine Or.inr ((AddSubgroup.eq_top_iff' _).2 fun y => ?_)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (hmem x).1 (h.ge x.2)
  obtain ⟨htriv, hequiv⟩ :=
    smul_eq_self_and_nonempty_addEquiv_of_simple hG hdisc' hprim' hsimple'
  refine ⟨fun g x hx => ?_, hequiv⟩
  have h := htriv g ((⟨x, hx⟩ : T) : T ⧸ S.addSubgroupOf T)
  rw [hmk, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at h
  exact h

/-- **Composition series of a finite `p`-primary module over a pro-`p` group.** Let `G` be a pro-`p`
group, that is, a compact zero-dimensional topological group whose quotients by open normal
subgroups are `p`-groups, and let `A` be a finite discrete `G`-module (the stabilizer of every
element is open) every element of which has `p`-power order. Then `A` has a composition series whose
factors are all isomorphic to `ℤ/pℤ` with the trivial action: there are `n` and `G`-stable subgroups
`0 = s₀ < s₁ < ⋯ < sₙ = A` such that, for every `i < n`, every `G`-stable subgroup `W` with
`sᵢ ≤ W ≤ sᵢ₊₁` is `sᵢ` or `sᵢ₊₁`, the group `G` acts trivially on `sᵢ₊₁ / sᵢ`, that is,
`g • x - x ∈ sᵢ` for all `g ∈ G` and `x ∈ sᵢ₊₁`, and `sᵢ₊₁ / sᵢ ≃+ ZMod p`. For `A = 0` this is the
series with `n = 0`.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, Corollary (1.6.13), p. 71 (not read; unverified),
for the simple modules; the composition series is derived here from it. -/
theorem exists_compositionSeries [Finite A]
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    (hdisc : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G))
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    ∃ (n : ℕ) (s : Fin (n + 1) → AddSubgroup A), s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
      (∀ i, ∀ g : G, ∀ x ∈ s i, g • x ∈ s i) ∧
      ∀ i : Fin n, s i.castSucc < s i.succ ∧
        (∀ W : AddSubgroup A, (∀ g : G, ∀ x ∈ W, g • x ∈ W) → s i.castSucc ≤ W → W ≤ s i.succ →
          W = s i.castSucc ∨ W = s i.succ) ∧
        (∀ g : G, ∀ x ∈ s i.succ, g • x - x ∈ s i.castSucc) ∧
        Nonempty ((s i.succ ⧸ (s i.castSucc).addSubgroupOf (s i.succ)) ≃+ ZMod p) := by
  -- the `G`-stable subgroups of `A`, ordered by inclusion
  let L := {S : AddSubgroup A // ∀ g : G, ∀ x ∈ S, g • x ∈ S}
  let b : L := ⟨⊥, fun g x hx => by simp [(AddSubgroup.mem_bot).1 hx]⟩
  let t : L := ⟨⊤, fun _ _ _ => AddSubgroup.mem_top _⟩
  have hbt : b ≤ t := bot_le (a := (⊤ : AddSubgroup A))
  obtain ⟨s, h0, n, hn, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le hbt
  refine ⟨n, fun i => (s i).1, congrArg Subtype.val h0, congrArg Subtype.val hn,
    fun i => (s i).2, fun i => ?_⟩
  have hi := hcov i i.2
  have hsimple (W : AddSubgroup A) (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W) (h₁ : (s i).1 ≤ W)
      (h₂ : W ≤ (s (i + 1)).1) : W = (s i).1 ∨ W = (s (i + 1)).1 :=
    (hi.eq_or_eq (c := ⟨W, hW⟩) h₁ h₂).imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact ⟨hi.lt, hsimple, smul_sub_mem_and_nonempty_addEquiv_of_simple_quotient hG hdisc hprim
    (s i).2 (s (i + 1)).2 hi.lt hsimple⟩

end ProPGroup
