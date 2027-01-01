/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Frattini
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.ZMod.UnitsCyclic
import MathlibExt.GroupTheory.GlaubermanZStar.SelfCentralizing
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct

/-!
# Finite groups of matrices over division rings of characteristic zero

Let `X` be a finite group of invertible `n × n` matrices over a division ring of characteristic
zero.

* If `m > 0`, every quotient of `X` of exponent dividing `m` has order bounded in terms of `n` and
  `m` (`exists_bound_quotient_exponent`; `exists_bound_pgroup_quotient` when `X` is a `p`-group).
  For a `p`-group, take a normal abelian subgroup `A` that is its own centralizer. The rational
  algebra spanned by `A` has at most `n` simple factors, so there is a family of at most `n`
  subgroups of `A` with cyclic quotients and trivial intersection, permuted by conjugation
  (`cyclic_kernels`). Sylow subgroups give the general case.
* There is a number `c`, depending on `n` only, such that if `X` is perfect and has no proper
  subgroup of index at most `c`, then its soluble normal subgroups are central
  (`central_solvable_normal`).

The other statements do not involve matrices.

* Let a finite group map onto a group `S`. Some subgroup `U` maps onto `S` while no proper subgroup
  of `U` does (`minimal_lift`). If `S` is simple and not soluble, such a `U` is perfect, the kernel
  of `U → S` is soluble, and `|S| ≤ r!` for the index `r` of any proper subgroup of `U`
  (`minimal_lift_properties`).
* A normal abelian subgroup `N` of a finite group `X` with `X ⧸ N` nilpotent lies in a normal
  abelian subgroup that contains its centralizer (`exists_selfcentralizing_over`).
* Let `A` be a normal abelian subgroup of a finite `p`-group `P` that contains its centralizer, and
  `L ≤ A` with `A ⧸ L` cyclic and `a ^ B = 1` on `L`, where at most `M` elements of `A` satisfy
  `a ^ B = 1`. If `t ∈ P` has order `d` modulo `A` and `a ^ B` is central for all `a ∈ P` with
  `a ^ d = 1`, then `d` divides a number depending on `B` and `M` only (`order_mod_abelian`).
* Of two powers of a prime the smaller divides the larger (`pp_comparable`).
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

-- Factoring out the kernel of a map to a commutative group costs at most the size of its
-- `m`-torsion when counting an image of exponent dividing `m`.
private theorem card_range_le_torsion {X W Y : Type} [Group X] [Group W]
    [CommGroup Y] [Finite Y] (π : X →* W) (f : X →* Y) (m : ℕ) (hw : ∀ w : W, w ^ m = 1) :
    Nat.card π.range ≤ Nat.card (f.ker.map π) * Nat.card {y : Y // y ^ m = 1} := by
  let g := f.rangeRestrict
  let u : f.range →* f.range := powMonoidHom m
  have hle : u.range.comap g ≤ π.ker ⊔ f.ker := by
    intro x hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨t, rfl⟩ := f.rangeRestrict_surjective z
    have he : f (t ^ m) = f x := by
      rw [map_pow]
      exact congrArg Subtype.val hz
    have ht : t ^ m ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hw]
    have hk : (t ^ m)⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    simpa using (π.ker ⊔ f.ker).mul_mem ((le_sup_left : π.ker ≤ π.ker ⊔ f.ker) ht)
      ((le_sup_right : f.ker ≤ π.ker ⊔ f.ker) hk)
  rw [← Subgroup.index_ker, ← Subgroup.relIndex_mul_index
    (le_sup_left : π.ker ≤ π.ker ⊔ f.ker), Subgroup.relIndex_sup_left, Subgroup.relIndex_ker]
  refine Nat.mul_le_mul_left _ ((Subgroup.index_antitone hle).trans ?_)
  rw [Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective, Subgroup.index_range]
  exact Nat.card_le_card_of_injective (fun y : u.ker =>
    (⟨y.1.1, congrArg Subtype.val (MonoidHom.mem_ker.mp y.2)⟩ : {y : Y // y ^ m = 1}))
      (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

private theorem card_torsion_cyclic (Y : Type) [CommGroup Y] [Finite Y] [IsCyclic Y]
    {m : ℕ} (hm : 0 < m) : Nat.card {y : Y // y ^ m = 1} ≤ m := by
  change Nat.card (powMonoidHom m : Y →* Y).ker ≤ m
  rw [IsCyclic.card_powMonoidHom_ker]
  exact Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)

private theorem card_torsion_of_cyclic_quotient (A : Type) [CommGroup A] [Finite A]
    (H : Subgroup A) [IsCyclic (A ⧸ H)] {m : ℕ} (hm : 0 < m) :
    Nat.card {y : A // y ^ m = 1} ≤ Nat.card H * m := by
  let U : Subgroup A := (powMonoidHom m : A →* A).ker
  let g : U →* A ⧸ H := (QuotientGroup.mk' H).comp U.subtype
  have hker : Nat.card g.ker ≤ Nat.card H := by
    rw [← Subgroup.card_map_of_injective (K := g.ker) U.subtype_injective]
    exact Subgroup.card_le_of_le (by
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hx))
  have hr : Nat.card g.range ≤ m := by
    refine (Subgroup.card_le_of_le (K := (powMonoidHom m : A ⧸ H →* A ⧸ H).ker) ?_).trans
      (card_torsion_cyclic (A ⧸ H) hm)
    rintro _ ⟨x, rfl⟩
    change g x ^ m = 1
    rw [← map_pow, show x ^ m = 1 from Subtype.ext (MonoidHom.mem_ker.mp x.2), map_one]
  change Nat.card U ≤ _
  rw [← Subgroup.card_ker_mul_card_range g]
  exact Nat.mul_le_mul hker hr

private theorem card_torsion_units_prime_pow (p k : ℕ) (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    Nat.card {y : (ZMod (p ^ k))ˣ // y ^ m = 1} ≤ 2 * m := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst p
    refine (card_torsion_of_cyclic_quotient _ (Subgroup.zpowers (-1)) hm).trans ?_
    rw [Nat.card_zpowers]
    exact Nat.mul_le_mul_right _ (orderOf_le_of_pow_eq_one (by decide) (by simp))
  · have := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    exact (card_torsion_cyclic _ hm).trans (by omega)

private theorem card_torsion_pi {ι : Type} [Fintype ι] (Y : ι → Type) [∀ i, Group (Y i)]
    [∀ i, Finite (Y i)] (m b : ℕ) (h : ∀ i, Nat.card {y : Y i // y ^ m = 1} ≤ b) :
    Nat.card {y : ∀ i, Y i // y ^ m = 1} ≤ b ^ Fintype.card ι := by
  refine (Nat.card_le_card_of_injective (fun y : {y : ∀ i, Y i // y ^ m = 1} =>
    (fun i => (⟨y.1 i, congrFun y.2 i⟩ : {z : Y i // z ^ m = 1})))
    (fun _ _ he => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))).trans ?_
  rw [Nat.card_pi]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => h i

-- A normal abelian subgroup with nilpotent quotient lies in one that contains its centralizer.
public theorem exists_selfcentralizing_over {X : Type} [Group X] [Finite X]
    (N : Subgroup X) [N.Normal] [IsMulCommutative N] [Group.IsNilpotent (X ⧸ N)] :
    ∃ A : Subgroup X, N ≤ A ∧ A.Normal ∧ IsMulCommutative A ∧
      Subgroup.centralizer (A : Set X) ≤ A := by
  classical
  have hex : ∃ k, ∃ A : Subgroup X, N ≤ A ∧ A.Normal ∧ IsMulCommutative A ∧
      Nat.card X - Nat.card A = k := ⟨_, N, le_rfl, inferInstance, inferInstance, rfl⟩
  obtain ⟨A, hNA, hn, ha, hA⟩ := Nat.find_spec hex
  have : Group.IsNilpotent (X ⧸ A) := Group.nilpotent_of_mulEquiv
    (QuotientGroup.quotientQuotientEquivQuotient N A hNA)
  refine ⟨A, hNA, hn, ha, ?_⟩
  let C := Subgroup.centralizer (A : Set X)
  have hac : A ≤ C := fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : A) ⟨x, hx⟩)
  let q := QuotientGroup.mk' A
  have hC : (C.map q).Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  suffices h : C.map q = ⊥ by
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    exact Subgroup.mem_bot.mp (h ▸ (show q x ∈ C.map q from ⟨x, hx, rfl⟩))
  by_contra hne
  obtain ⟨x, hx, hnx⟩ : ∃ x ∈ C.map q ⊓ Subgroup.center (X ⧸ A), x ≠ 1 := by
    by_contra! hall
    exact (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
      (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
  let L := Subgroup.zpowers x
  have hL : L.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le_of_mem hx.2)
  let B := L.comap q
  have hAB : A ≤ B := by
    intro a h
    change q a ∈ L
    rw [show q a = 1 from (QuotientGroup.eq_one_iff a).mpr h]
    exact L.one_mem
  have hBC : B ≤ C := by
    have h : B ≤ (C.map q).comap q := Subgroup.comap_mono (Subgroup.zpowers_le_of_mem hx.1)
    rwa [Subgroup.comap_map_eq, show q.ker = A from QuotientGroup.ker_mk' A,
      sup_of_le_left hac] at h
  let f : B →* L := (q.comp B.subtype).codRestrict L (fun b => b.2)
  have hab : IsMulCommutative B := by
    apply f.isMulCommutative_of_isCyclic_of_ker_le_center
    intro a h
    have ha : (a : X) ∈ A := (QuotientGroup.eq_one_iff _).mp
      (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
    exact Subgroup.mem_center_iff.mpr fun b =>
      Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hBC b.2)) _ ha).symm
  have hm := Nat.find_min' hex ⟨B, hNA.trans hAB, hL.comap _, hab, rfl⟩
  have := B.card_le_card_group
  have heq : A = B := Subgroup.eq_of_le_of_card_ge hAB (by omega)
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective A x
  have hyB : y ∈ B := show q y ∈ L from hy.symm ▸ Subgroup.mem_zpowers x
  rw [← heq] at hyB
  exact hnx (hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyB))

-- The pointwise stabilizer of a family of permuted kernels has bounded index.
private theorem kernel_stabilizer {X A ι : Type} [Group X] [Group A] [Fintype ι]
    (θ : X →* MulAut A) (L : ι → Subgroup A)
    (h : ∀ x : X, ∀ i, ∃ j, ∀ a : A, θ x a ∈ L i ↔ a ∈ L j) :
    ∃ B : Subgroup X, B.index ≤ Fintype.card ι ^ Fintype.card ι ∧
      ∀ b : B, ∀ i, (L i).map ((θ b).toMonoidHom) = L i := by
  classical
  let B : Subgroup X :=
    { carrier := {x | ∀ i a, θ x a ∈ L i ↔ a ∈ L i}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy i a
        rw [map_mul, MulAut.mul_apply, hx, hy]
      inv_mem' := by
        intro x hx i a
        simpa only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          using (hx i (θ x⁻¹ a)).symm }
  choose s hs using h
  refine ⟨B, ?_, ?_⟩
  · let f : X ⧸ B → (ι → ι) := fun q => s (Quotient.out q)⁻¹
    have hinj : Function.Injective f := by
      intro q r heq
      have hmem : (Quotient.out q)⁻¹ * Quotient.out r ∈ B := by
        intro i a
        rw [map_mul, MulAut.mul_apply, hs, show s (Quotient.out q)⁻¹ i = s (Quotient.out r)⁻¹ i
          from congrFun heq i, ← hs, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          MulAut.one_apply]
      exact (Quotient.out_eq q).symm.trans ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq r))
    exact (Nat.card_le_card_of_injective f hinj).trans (by simp [Nat.card_eq_fintype_card])
  · intro b i
    ext a
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (b.2 i c).mpr hc
    · intro ha
      obtain ⟨c, rfl⟩ := (θ b).surjective a
      exact ⟨c, (b.2 i c).mp ha, rfl⟩

private theorem exists_cyclic_actions {X A ι : Type} [Group X] [CommGroup A]
    (θ : X →* MulAut A) (L : ι → Subgroup A)
    (hsep : ∀ a, (∀ i, a ∈ L i) → a = 1) (hc : ∀ i, IsCyclic (A ⧸ L i))
    (hf : ∀ x i, (L i).map (θ x).toMonoidHom = L i) :
    ∃ f : X →* ∀ i, (ZMod (Nat.card (A ⧸ L i)))ˣ, f.ker ≤ θ.ker := by
  let F (i : ι) : X →* MulAut (A ⧸ L i) :=
    { toFun x := QuotientGroup.congr (L i) (L i) (θ x) (hf x i)
      map_one' := by
        ext a
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        simp
      map_mul' := by
        intro x y
        ext a
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        simp
        rfl }
  let e (i : ι) := IsCyclic.mulAutMulEquiv (A ⧸ L i)
  refine ⟨MonoidHom.pi fun i => (e i).toMonoidHom.comp (F i), ?_⟩
  intro x hx
  rw [MonoidHom.mem_ker]
  ext a
  change θ x a = a
  rw [← inv_mul_eq_one]
  apply hsep
  intro i
  have he : e i (F i x) = 1 := congrFun (MonoidHom.mem_ker.mp hx) i
  have he' := (e i).injective (he.trans (map_one (e i)).symm)
  apply QuotientGroup.eq.mp
  exact congrArg (fun u : MulAut (A ⧸ L i) => u (a : A ⧸ L i)) he'

private theorem card_range_of_kernels {X A W ι : Type} [Group X] [Finite X] [CommGroup A]
    [Finite A] [Group W] [Fintype ι] (θ : X →* MulAut A) (L : ι → Subgroup A)
    (hsep : ∀ a, (∀ i, a ∈ L i) → a = 1) (hc : ∀ i, IsCyclic (A ⧸ L i))
    (hf : ∀ x i, (L i).map (θ x).toMonoidHom = L i) (p : ℕ) (hp : p.Prime)
    (hpA : IsPGroup p A) (π : X →* W) {m : ℕ} (hm : 0 < m) (hw : ∀ w : W, w ^ m = 1) :
    Nat.card π.range ≤ Nat.card (θ.ker.map π) * (2 * m) ^ Fintype.card ι := by
  have : Finite (θ.ker.map π) := Finite.of_surjective _ (π.subgroupMap_surjective θ.ker)
  let D (i : ι) := (ZMod (Nat.card (A ⧸ L i)))ˣ
  have inst (i : ι) : NeZero (Nat.card (A ⧸ L i)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨f, hker⟩ := exists_cyclic_actions θ L hsep hc hf
  refine (card_range_le_torsion π f m hw).trans (Nat.mul_le_mul
    (Subgroup.card_le_of_le (Subgroup.map_mono hker)) (card_torsion_pi D _ _ ?_))
  intro i
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hpA.to_quotient (L i))
  unfold D
  rw [hk]
  exact card_torsion_units_prime_pow p k hp hm

open scoped Matrix

section Centre
open scoped commutatorElement

-- Of two powers of a prime, the smaller divides the larger.
public theorem pp_comparable {p a b : ℕ} (hp : p.Prime) (ha : ∃ k, a = p ^ k)
    (hb : ∃ k, b = p ^ k) (h : a ≤ b) : a ∣ b := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp h)

private theorem pp_le_dvd {p a b c : ℕ} (hp : p.Prime) (ha : ∃ k, a = p ^ k)
    (hb : ∃ k, b = p ^ k) (h : a ≤ b * c) : a ∣ b * c.factorial := by
  rcases le_total a b with hab | hba
  · exact (pp_comparable hp ha hb hab).trans (dvd_mul_right _ _)
  obtain ⟨d, hd⟩ := pp_comparable hp hb ha hba
  have hpos : 0 < b := by obtain ⟨i, rfl⟩ := hb; exact pow_pos hp.pos _
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨i, hi⟩ := ha
    rw [hd, h0, mul_zero] at hi
    exact (pow_pos hp.pos i).ne hi
  rw [hd] at h ⊢
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hdpos (Nat.le_of_mul_le_mul_left h hpos))

private theorem order_automorphism_mul_dvd {p : ℕ} [Fact p.Prime] {A : Type} [CommGroup A]
    [Finite A] (ha : IsPGroup p A) (θ : MulAut A) (hθ : ∃ k, orderOf θ = p ^ k)
    (y : A) (hy : θ y = y) (L : Subgroup A) [IsCyclic (A ⧸ L)] {B M : ℕ}
    (hl : ∀ a ∈ L, a ^ B = 1) (hM : Nat.card {a : A // a ^ B = 1} ≤ M) :
    orderOf θ * orderOf y ∣ Nat.card A * (M ^ M).factorial := by
  classical
  let F : A →* A := θ.toMonoidHom * (MonoidHom.id A)⁻¹
  have hf (a : A) : F a = θ a * a⁻¹ := rfl
  have hfix : Subgroup.zpowers y ≤ F.ker := Subgroup.zpowers_le_of_mem
    (MonoidHom.mem_ker.mpr (by rw [hf, hy, mul_inv_cancel]))
  have hcard : orderOf y ∣ Nat.card F.ker := by
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hfix
  obtain ⟨v, hv⟩ := IsCyclic.exists_monoid_generator (α := A ⧸ L)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective v
  have hr (j : ℕ) : (θ ^ j) u * u⁻¹ ∈ F.range := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := F.range.mul_mem (show F ((θ ^ j) u) ∈ F.range from ⟨_, rfl⟩) ih
      rw [hf, mul_assoc, inv_mul_cancel_left, ← MulAut.mul_apply, ← pow_succ'] at hh
      exact hh
  let W := {a : A // a ^ B = 1}
  let r (j : Fin (orderOf θ)) : F.range × (L → W) :=
    (⟨_, hr j⟩, fun a => ⟨(θ ^ (j : ℕ)) a, by rw [← map_pow, hl _ a.2, map_one]⟩)
  have hi : Function.Injective r := by
    intro i j he
    have hu : (θ ^ (i : ℕ)) u = (θ ^ (j : ℕ)) u :=
      mul_right_cancel (congrArg Subtype.val (congrArg Prod.fst he))
    have ht (a : L) : (θ ^ (i : ℕ)) a = (θ ^ (j : ℕ)) a :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd he) a)
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := θ) i.isLt j.isLt
    apply MulEquiv.ext
    intro a
    obtain ⟨n, hn⟩ := hv (a : A ⧸ L)
    have hm : (u ^ n)⁻¹ * a ∈ L := QuotientGroup.eq.mp (by simpa using hn)
    have h := ht ⟨_, hm⟩
    simp only [map_mul, map_inv, map_pow, hu, mul_right_inj] at h
    exact h
  have hL : Nat.card L ≤ M := (Nat.card_le_card_of_injective
    (fun a : L => (⟨a.val, hl _ a.2⟩ : W)) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))).trans hM
  have hle := Nat.card_le_card_of_injective r hi
  rw [Nat.card_fin, Nat.card_prod, Nat.card_fun] at hle
  have hp : 0 < M := lt_of_lt_of_le Nat.card_pos hL
  have hd := pp_le_dvd (Fact.out : Nat.Prime p) hθ (IsPGroup.iff_card.mp (ha.to_subgroup F.range))
    (hle.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hM _).trans
      (Nat.pow_le_pow_right hp hL))))
  rw [← Subgroup.card_ker_mul_card_range F, mul_assoc, mul_comm (orderOf θ)]
  exact Nat.mul_dvd_mul hcard hd

private theorem cyclic_power_lift {A : Type} [CommGroup A] [Finite A] (L : Subgroup A)
    [IsCyclic (A ⧸ L)] (y : A) (d c l : ℕ) (hl : Nat.card L ∣ l)
    (h : d * orderOf y ∣ Nat.card A * c) :
    ∃ w : A, w ^ d = y ^ (l * c * l) := by
  let q := QuotientGroup.mk' L
  let m := Nat.card (A ⧸ L)
  have hd : d * orderOf (q y) ∣ m * (l * c) := by
    refine (Nat.mul_dvd_mul_left d (orderOf_map_dvd q y)).trans (h.trans ?_)
    rw [← L.card_mul_index, mul_comm (Nat.card L), mul_assoc]
    exact Nat.mul_dvd_mul_left m (Nat.mul_dvd_mul_right hl _)
  let g := powMonoidHom d (α := A ⧸ L)
  have hd' : (q (y ^ (l * c))) ^ Nat.card g.range = 1 := by
    rw [map_pow, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < Nat.card g.ker from Nat.card_pos)
    rw [mul_left_comm, show Nat.card g.ker * Nat.card g.range = m from
      Subgroup.card_ker_mul_card_range g, mul_comm (l * c)]
    refine dvd_trans (Nat.mul_dvd_mul_right ?_ _) hd
    exact (IsCyclic.card_powMonoidHom_ker (A ⧸ L) d).dvd.trans (Nat.gcd_dvd_right _ _)
  have hsub : Subgroup.zpowers (q (y ^ (l * c))) ≤ g.range := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hd'
  obtain ⟨v, hv⟩ := hsub (Subgroup.mem_zpowers _)
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective L v
  have hm : (w ^ d)⁻¹ * y ^ (l * c) ∈ L := by
    apply QuotientGroup.eq.mp
    change q (w ^ d) = q (y ^ (l * c))
    rw [map_pow]
    exact hv
  have he : ((w ^ d)⁻¹ * y ^ (l * c)) ^ l = 1 :=
    congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp (show orderOf (⟨_, hm⟩ : L) ∣ l from
      dvd_trans (orderOf_dvd_natCard _) hl))
  rw [mul_pow, inv_pow, inv_mul_eq_one, pow_right_comm w, ← pow_mul y] at he
  exact ⟨w ^ l, he⟩

private theorem comm_power {X : Type} [Group X] {x y : X} (hc : ⁅y, x⁆ ∈ Subgroup.center X)
    (k : ℕ) : (x * y) ^ k = ⁅y, x⁆ ^ k.choose 2 * (x ^ k * y ^ k) := by
  let z := ⁅y, x⁆
  have hz (w : X) : Commute w z := Subgroup.mem_center_iff.mp hc w
  change (x * y) ^ k = z ^ k.choose 2 * (x ^ k * y ^ k)
  induction k with
  | zero => simp
  | succ k ih =>
    have hyx : y ^ k * x = z ^ k * (x * y ^ k) := by
      rw [(hz y).commutatorElement_pow_left, commutatorElement_def]
      simp [mul_assoc]
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm k, pow_add,
      pow_succ x, pow_succ y]
    simp only [mul_assoc]
    rw [← mul_assoc (y ^ k), hyx, mul_assoc (z ^ k), ← mul_assoc (x ^ k),
      ((hz (x ^ k)).pow_right k).eq]
    simp only [mul_assoc]

private theorem central_power_adjustment {P : Type} [Group P] (A : Subgroup P) [A.Normal]
    [IsMulCommutative A] (x w : P) (hw : w ∈ A) (d B : ℕ)
    (h : w ^ d = x ^ d) (hB : ∀ a : P, a ^ d = 1 → a ^ B ∈ Subgroup.center P) :
    (((w⁻¹) ^ B * x ^ B) ^ 2) ^ d = 1 := by
  let a := w⁻¹
  have ha : a ∈ A := A.inv_mem hw
  have hmem : ⁅x, a⁆ ∈ A := A.mul_mem (Subgroup.Normal.conj_mem a ha x) (A.inv_mem ha)
  have hcom : Commute a ⁅x, a⁆ := congrArg Subtype.val
    (mul_comm' (⟨a, ha⟩ : A) ⟨_, hmem⟩)
  have hd : ⁅x, a⁆ ^ d = 1 := by
    rw [hcom.commutatorElement_pow_right, commutatorElement_eq_one_iff_mul_comm]
    unfold a
    rw [inv_pow, h]
    exact ((Commute.refl x).pow_right d).inv_right.eq
  have hc : ⁅x, a ^ B⁆ ∈ Subgroup.center P := by
    rw [← hcom.commutatorElement_pow_right]; exact hB _ hd
  have h' : ⁅x, a ^ B⁆ ^ B = ⁅x ^ B, a ^ B⁆ :=
    (show Commute x ⁅x, a ^ B⁆ from Subgroup.mem_center_iff.mp hc x).commutatorElement_pow_left _
  have hc' : ⁅x ^ B, a ^ B⁆ ∈ Subgroup.center P := h' ▸ (Subgroup.center P).pow_mem hc B
  have he : ⁅x ^ B, a ^ B⁆ ^ d = 1 := by
    rw [← h', ← hcom.commutatorElement_pow_right, pow_right_comm _ B d,
      pow_right_comm _ B d, hd, one_pow, one_pow]
  change ((a ^ B * x ^ B) ^ 2) ^ d = 1
  rw [← pow_mul, comm_power hc', Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _
    (by decide : 0 < 2), pow_mul _ d, he, one_pow, one_mul]
  unfold a
  rw [inv_pow, inv_pow, inv_mul_eq_one, pow_right_comm w, pow_right_comm x, pow_mul w,
    pow_mul x, pow_right_comm w, pow_right_comm x, h]

-- If `A` contains its centralizer, the order of `t` modulo `A` divides a number that depends on `B`
-- and `M` only.
public theorem order_mod_abelian {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hp : IsPGroup p P) (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hcent : Subgroup.centralizer (A : Set P) ≤ A)
    (L : Subgroup A) [IsCyclic (A ⧸ L)] {B M : ℕ}
    (hl : ∀ a ∈ L, a ^ B = 1) (hM : Nat.card {a : A // a ^ B = 1} ≤ M)
    (t : P) (hB : ∀ a : P, a ^ orderOf (QuotientGroup.mk' A t) = 1 →
      a ^ B ∈ Subgroup.center P) :
    orderOf (QuotientGroup.mk' A t) ∣
      M.factorial * (M ^ M).factorial * M.factorial * B * 2 * B := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let q := QuotientGroup.mk' A
  let d := orderOf (q t)
  let φ : P →* MulAut A := MulAut.conjNormal
  have hker (x : P) : φ x = 1 ↔ q x = 1 := by
    rw [show q = QuotientGroup.mk' A from rfl, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro h
      apply hcent
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have he := congrArg (fun v : MulAut A => (v ⟨a, ha⟩ : P)) h
      simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    · intro h
      ext a
      change x * a.val * x⁻¹ = a.val
      rw [mul_inv_eq_iff_eq_mul]
      exact congrArg Subtype.val (mul_comm (⟨x, h⟩ : A) a)
  have hd : d = orderOf (φ t) := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow, ← hker, map_pow, pow_orderOf_eq_one]
    · apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow, hker, map_pow, pow_orderOf_eq_one]
  have htd : t ^ d ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change q (t ^ d) = 1
    rw [map_pow, pow_orderOf_eq_one])
  let y : A := ⟨_, htd⟩
  have hy : φ t y = y := Subtype.ext (by
    change t * t ^ d * t⁻¹ = t ^ d
    rw [mul_inv_eq_iff_eq_mul, ← pow_succ', pow_succ])
  have hθ : ∃ k, orderOf (φ t) = p ^ k := hd ▸ IsPGroup.iff_orderOf.mp (hp.to_quotient A) (q t)
  have hdiv := order_automorphism_mul_dvd (hp.to_subgroup A) (φ t) hθ y hy L hl hM
  rw [← hd] at hdiv
  have hL : Nat.card L ≤ M := (Nat.card_le_card_of_injective
    (fun a : L => (⟨a.val, hl _ a.2⟩ : {a : A // a ^ B = 1}))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))).trans hM
  obtain ⟨w, hw⟩ := cyclic_power_lift L y d _ M.factorial (Nat.dvd_factorial Nat.card_pos hL) hdiv
  let r := M.factorial * (M ^ M).factorial * M.factorial
  have hw' : w.val ^ d = (t ^ r) ^ d := by
    rw [pow_right_comm t]
    exact congrArg Subtype.val hw
  have he := central_power_adjustment A _ _ w.2 d B hw' hB
  have hc := hcent (show ((w.val⁻¹ ^ B * (t ^ r) ^ B) ^ 2) ^ B ∈ Subgroup.centralizer (A : Set P)
    from Subgroup.mem_centralizer_iff.mpr fun a _ => Subgroup.mem_center_iff.mp (hB _ he) a)
  have hq : q (((w.val⁻¹ ^ B * (t ^ r) ^ B) ^ 2) ^ B) = 1 := (QuotientGroup.eq_one_iff _).mpr hc
  have hwq : q w = 1 := (QuotientGroup.eq_one_iff _).mpr w.2
  simp only [map_pow, map_mul, map_inv, hwq, inv_one, one_pow, one_mul, ← pow_mul] at hq
  rw [← mul_assoc _ 2 B] at hq
  exact orderOf_dvd_of_pow_eq_one hq

end Centre

-- A commutative semisimple ring embedded in `n × n` matrices over a division ring has at most `n`
-- maximal ideals.
private theorem card_spectrum {T R : Type} [DivisionRing T] [CommRing R] [IsSemisimpleRing R]
    [Fintype (MaximalSpectrum R)] {n : ℕ} (f : R →+* Matrix (Fin n) (Fin n) T)
    (hf : Function.Injective f) : Fintype.card (MaximalSpectrum R) ≤ n := by
  classical
  let e := IsArtinianRing.equivPi R
  let d (i : MaximalSpectrum R) : (j : MaximalSpectrum R) → R ⧸ j.asIdeal :=
    fun j => if i = j then 1 else 0
  let E i := f (e.symm (d i))
  apply card_le_of_orthogonal E
  · intro i h
    have hd : d i = 0 := e.symm.injective (hf (h.trans (map_zero _).symm) |>.trans
      (map_zero _).symm)
    have := congrFun hd i
    simp [d] at this
  · intro i
    unfold E
    rw [← map_mul, ← map_mul]
    congr 2
    funext j
    by_cases h : i = j <;> simp [d, h]
  · intro i j hij
    unfold E
    rw [← map_mul, ← map_mul]
    have h : d i * d j = 0 := by
      funext k
      by_cases he : i = k
      · subst k
        simp [d, Ne.symm hij]
      · simp [d, he]
    rw [h, map_zero, map_zero]

private theorem cyclic_kernels_of_ring {X A R : Type} [Group X] [CommGroup A] [Finite A]
    [CommRing R] [IsSemisimpleRing R] (θ : X →* MulAut A) (a : A →* R)
    (ha : Function.Injective a)
    (h : ∀ x, ∃ f : R →+* R, Function.Surjective f ∧ ∀ t, f (a t) = a (θ x t)) :
    ∃ L : MaximalSpectrum R → Subgroup A, (∀ t, (∀ i, t ∈ L i) → t = 1) ∧
      (∀ i, IsCyclic (A ⧸ L i)) ∧ ∀ x : X, ∀ i, ∃ j, ∀ t, θ x t ∈ L i ↔ t ∈ L j := by
  let g (i : MaximalSpectrum R) : A →* (R ⧸ i.asIdeal)ˣ :=
    ((Ideal.Quotient.mk i.asIdeal).toMonoidHom.comp a).toHomUnits
  have hmem (i : MaximalSpectrum R) (t : A) : t ∈ (g i).ker ↔ a t - 1 ∈ i.asIdeal := by
    rw [MonoidHom.mem_ker, ← Units.val_inj]
    change Ideal.Quotient.mk _ (a t) = 1 ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  refine ⟨fun i => (g i).ker, ?_, ?_, ?_⟩
  · intro t ht
    apply ha
    rw [map_one]
    apply (IsArtinianRing.equivPi R).injective
    rw [map_one]
    funext i
    exact congrArg (fun u : (R ⧸ i.asIdeal)ˣ => u.val) (MonoidHom.mem_ker.mp (ht i))
  · intro i
    have : Finite (g i).range := Finite.of_surjective _ (g i).rangeRestrict_surjective
    exact isCyclic_of_injective (QuotientGroup.quotientKerEquivRange (g i)).toMonoidHom
      (MulEquiv.injective _)
  · intro x i
    obtain ⟨f, hf, hfa⟩ := h x
    refine ⟨⟨i.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩, fun t => ?_⟩
    rw [hmem, hmem]
    change _ ↔ f (a t - 1) ∈ i.asIdeal
    rw [map_sub, map_one, hfa]

-- The rational algebra generated by an abelian normal subgroup is stable by conjugation.
private theorem lift_conjugation {X A M : Type} [Group X] [Group A] [Ring M] [Algebra ℚ M]
    (θ : X →* MulAut A) (u : X →* Mˣ) (v : A →* M)
    (hc : ∀ x t, v (θ x t) = ↑(u x) * v t * ↑(u x⁻¹))
    (F : MonoidAlgebra ℚ A →+* M)
    (hF : ∀ r, F r = MonoidAlgebra.lift ℚ M A v r) (x : X) :
    ∃ f : (MonoidAlgebra ℚ A ⧸ RingHom.ker F) →+* (MonoidAlgebra ℚ A ⧸ RingHom.ker F),
      Function.Surjective f ∧ ∀ t, f (Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ A t)) =
        Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ A (θ x t)) := by
  let d (y : X) := MonoidAlgebra.mapDomainAlgHom ℚ ℚ (θ y).toMonoidHom
  have hd (y : X) (t : A) : d y (MonoidAlgebra.of ℚ A t) = MonoidAlgebra.of ℚ A (θ y t) := by
    simp [d, MonoidAlgebra.of_apply]
  have hv (r : MonoidAlgebra ℚ A) : F (d x r) = ↑(u x) * F r * ↑(u x⁻¹) := by
    simp only [hF]
    induction r using MonoidAlgebra.induction_on with
    | of t => rw [hd, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, hc]
    | add r s hr hs => rw [map_add, map_add, map_add, hr, hs, mul_add, add_mul]
    | smul c r hr => rw [map_smul, map_smul, map_smul, hr, mul_smul_comm, smul_mul_assoc]
  let q := Ideal.Quotient.mk (RingHom.ker F)
  have hk : ∀ r ∈ RingHom.ker F, (q.comp (d x).toRingHom) r = 0 := by
    intro r hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change F (d x r) = 0
    rw [hv, RingHom.mem_ker.mp hr, mul_zero, zero_mul]
  refine ⟨Ideal.Quotient.lift _ _ hk, ?_, fun t => ?_⟩
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨q (d x⁻¹ r), ?_⟩
    have hr : d x (d x⁻¹ r) = r := by
      induction r using MonoidAlgebra.induction_on with
      | of t =>
        rw [hd, hd, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      | add r s hr hs => rw [map_add, map_add, hr, hs]
      | smul c r hr => rw [map_smul, map_smul, hr]
    change q (d x (d x⁻¹ r)) = q r
    rw [hr]
  · change q (d x (MonoidAlgebra.of ℚ A t)) = _
    rw [hd]

-- A finite abelian group acted on through conjugation inside `n × n` matrices over a division ring
-- of characteristic zero admits a family of at most `n` subgroups with cyclic quotients, meeting
-- trivially and permuted by the action.
public theorem cyclic_kernels {X A T : Type} [Group X] [CommGroup A] [Finite A]
    [DivisionRing T] [CharZero T] {n : ℕ} (θ : X →* MulAut A)
    (u : X →* (Matrix (Fin n) (Fin n) T)ˣ) (v : A →* Matrix (Fin n) (Fin n) T)
    (hv : Function.Injective v) (hc : ∀ x t, v (θ x t) = (u x).val * v t * (u x⁻¹).val) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Subgroup A), Fintype.card ι ≤ n ∧
      (∀ t, (∀ i, t ∈ L i) → t = 1) ∧ (∀ i, IsCyclic (A ⧸ L i)) ∧
        ∀ x : X, ∀ i, ∃ j, ∀ t, θ x t ∈ L i ↔ t ∈ L j := by
  let F := (MonoidAlgebra.lift ℚ _ A v).toRingHom
  let R := MonoidAlgebra ℚ A ⧸ RingHom.ker F
  let q := Ideal.Quotient.mk (RingHom.ker F)
  let a : A →* R := q.toMonoidHom.comp (MonoidAlgebra.of ℚ A)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : NeZero (Nat.card A : ℚ) := ⟨by exact_mod_cast (Nat.card_pos (α := A)).ne'⟩
  have : IsSemisimpleRing R := RingHom.isSemisimpleRing_of_surjective q hq
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hinj : Function.Injective a := by
    intro s t he
    apply hv
    have h := congrArg F.kerLift he
    change MonoidAlgebra.lift ℚ _ A v (MonoidAlgebra.of ℚ A s) =
      MonoidAlgebra.lift ℚ _ A v (MonoidAlgebra.of ℚ A t) at h
    simpa only [MonoidAlgebra.lift_of] using h
  obtain ⟨L, hs, hcyc, hperm⟩ := cyclic_kernels_of_ring θ a hinj
    (lift_conjugation θ u v hc F (fun _ => rfl))
  exact ⟨_, inferInstance, L, card_spectrum F.kerLift F.kerLift_injective, hs, hcyc, hperm⟩

-- Quotients of exponent dividing `m` of finite `p`-groups of `n × n` matrices have bounded order.
public theorem exists_bound_pgroup_quotient (n m : ℕ) (hm : 0 < m) :
    ∃ b : ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T]
      (X : Type) [Group X] [Finite X] (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ),
      Function.Injective ρ → ∀ p : ℕ, p.Prime → IsPGroup p X →
        ∀ (W : Type) [Group W] (π : X →* W),
          Function.Surjective π → (∀ w : W, w ^ m = 1) → Nat.card W ≤ b := by
  refine ⟨m ^ n * (2 * m) ^ n * (n + 1) ^ n, fun T _ _ X _ _ ρ hρ p hp hX W _ π hπ hw => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent X := hX.isNilpotent
  have : Finite W := Finite.of_surjective π hπ
  obtain ⟨A, hn, ha, hcent⟩ := GlaubermanZStar.exists_normal_eq_centralizer X
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let θ : X →* MulAut A := MulAut.conjNormal
  let v : A →* Matrix (Fin n) (Fin n) T :=
    { toFun a := (ρ a).val
      map_one' := by simp
      map_mul' := by simp }
  have hv : Function.Injective v := fun _ _ he => Subtype.ext (hρ (Units.ext he))
  have hc (x : X) (t : A) : v (θ x t) = (ρ x).val * v t * (ρ x⁻¹).val := by
    simp [v, θ, MulAut.conjNormal_apply]
  obtain ⟨ι, hι, L, hcard, hsep, hcyc, horb⟩ := cyclic_kernels θ ρ v hv hc
  have hA : Nat.card (A.map π) ≤ m ^ n := by
    let f : A →* ∀ i, A ⧸ L i := MonoidHom.pi fun i => QuotientGroup.mk' (L i)
    have hf : f.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro t ht
      exact Subgroup.mem_bot.mpr (hsep t fun i =>
        (QuotientGroup.eq_one_iff t).mp (congrFun (MonoidHom.mem_ker.mp ht) i))
    have h := card_range_le_torsion (π.comp A.subtype) f m hw
    rw [hf, Subgroup.map_bot, Subgroup.card_bot, one_mul, MonoidHom.range_comp,
      Subgroup.range_subtype] at h
    refine h.trans ((card_torsion_pi (fun i => A ⧸ L i) m m ?_).trans
      (Nat.pow_le_pow_right hm hcard))
    exact fun i => card_torsion_cyclic _ hm
  obtain ⟨B, hb, hfix⟩ := kernel_stabilizer θ L horb
  have hker : (θ.comp B.subtype).ker.map (π.comp B.subtype) ≤ A.map π := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨b, hcent.le ?_, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have he : θ b = 1 := MonoidHom.mem_ker.mp hb
    have h := congrArg (fun e : MulAut A => (e ⟨a, ha⟩ : X)) he
    simp only [θ, MulAut.conjNormal_apply, MulAut.one_apply] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hB := card_range_of_kernels (θ.comp B.subtype) L hsep hcyc hfix p hp
    (hX.to_subgroup A) (π.comp B.subtype) hm hw
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at hB
  rw [← (B.map π).card_mul_index]
  refine Nat.mul_le_mul (hB.trans (Nat.mul_le_mul ((Subgroup.card_le_of_le hker).trans hA)
    (Nat.pow_le_pow_right (by omega) hcard))) ?_
  exact (Nat.le_of_dvd (show 0 < B.index from Subgroup.index_pos) (B.index_map_dvd hπ)).trans
    (hb.trans ((Nat.pow_le_pow_left (hcard.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hcard)))

-- Quotients of exponent dividing `m` of finite groups of `n × n` matrices have bounded order.
public theorem exists_bound_quotient_exponent (n m : ℕ) (hm : 0 < m) :
    ∃ b : ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T]
      (X : Type) [Group X] [Finite X] (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ),
      Function.Injective ρ → ∀ (W : Type) [Group W] (π : X →* W),
        Function.Surjective π → (∀ w : W, w ^ m = 1) → Nat.card W ≤ b := by
  obtain ⟨b, hb⟩ := exists_bound_pgroup_quotient n m hm
  refine ⟨(b + 1) ^ m.primeFactors.card, fun T _ _ X _ _ ρ hρ W _ π hπ hw => ?_⟩
  have : Finite W := Finite.of_surjective π hπ
  have hs : (Nat.card W).primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    exact Nat.mem_primeFactors.mpr ⟨hprime, hx ▸ orderOf_dvd_of_pow_eq_one (hw x), hm.ne'⟩
  refine (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := W)).ne').le.trans ?_
  refine (Finset.prod_le_pow_card _ _ (b + 1) ?_).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_card hs))
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have : Fact p.Prime := ⟨hprime⟩
  let P : Sylow p X := default
  rw [← (P.mapSurjective hπ).card_eq_multiplicity, Sylow.coe_mapSurjective]
  refine le_trans (hb T P (ρ.comp P.1.subtype) (hρ.comp P.1.subtype_injective) p hprime
    P.2.1 _ (π.subgroupMap P.1) (π.subgroupMap_surjective _) ?_) (Nat.le_succ b)
  intro w
  exact Subtype.ext (by simpa using hw (w : W))

private theorem central_of_cyclic_actions {T X : Type} [DivisionRing T] [CharZero T]
    [Group X] [Finite X] {n : ℕ} (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ)
    (hρ : Function.Injective ρ) (A : Subgroup X) [A.Normal] [IsMulCommutative A]
    (hb : ∀ B : Subgroup X, B.index ≤ (n + 1) ^ n → B = ⊤)
    (hu : ∀ d : ℕ, d ∣ Monoid.exponent A → ∀ f : X →* (ZMod d)ˣ, ∀ x, f x = 1) :
    A ≤ Subgroup.center X := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let θ : X →* MulAut A := MulAut.conjNormal
  let v : A →* Matrix (Fin n) (Fin n) T :=
    { toFun a := (ρ a).val
      map_one' := by simp
      map_mul' := by simp }
  have hv : Function.Injective v := fun _ _ he => Subtype.ext (hρ (Units.ext he))
  have hc (x : X) (t : A) : v (θ x t) = (ρ x).val * v t * (ρ x⁻¹).val := by
    simp [v, θ, MulAut.conjNormal_apply]
  obtain ⟨ι, hι, L, hcard, hsep, hcyc, horb⟩ := cyclic_kernels θ ρ v hv hc
  obtain ⟨B, hB, hfix⟩ := kernel_stabilizer θ L horb
  have heq := hb B (hB.trans ((Nat.pow_le_pow_left (hcard.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hcard)))
  obtain ⟨f, hf⟩ := exists_cyclic_actions θ L hsep hcyc (fun x => hfix ⟨x, by simp [heq]⟩)
  intro a ha
  refine Subgroup.mem_center_iff.mpr fun x => ?_
  have hx : x ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    funext i
    let g : X →* (ZMod (Nat.card (A ⧸ L i)))ˣ := (Pi.evalMonoidHom _ i).comp f
    refine hu _ ?_ g x
    rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro z
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_pow, Monoid.pow_exponent_eq_one, QuotientGroup.mk_one]
  have hx' := congrArg (fun e : MulAut A => (e ⟨a, ha⟩ : X)) (MonoidHom.mem_ker.mp (hf hx))
  simp only [θ, MulAut.conjNormal_apply, MulAut.one_apply] at hx'
  exact mul_inv_eq_iff_eq_mul.mp hx'

private theorem commutative_of_large_prime {T X : Type} [DivisionRing T] [CharZero T]
    [Group X] [Finite X] {n p : ℕ} (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ)
    (hρ : Function.Injective ρ) (hp : p.Prime) (hp' : (n + 1) ^ n < p)
    (he : ∀ x : X, x ^ p = 1) : IsMulCommutative X := by
  have : Fact p.Prime := ⟨hp⟩
  have hX : IsPGroup p X := fun x => ⟨1, by simpa using he x⟩
  have : Group.IsNilpotent X := hX.isNilpotent
  obtain ⟨A, hn, ha, hcent⟩ := GlaubermanZStar.exists_normal_eq_centralizer X
  have hc : A ≤ Subgroup.center X := by
    refine central_of_cyclic_actions ρ hρ A ?_ ?_
    · intro B hb
      obtain ⟨k, hk⟩ := hX.index B
      apply Subgroup.index_eq_one.mp
      cases k with
      | zero => simpa using hk
      | succ k =>
        have hle : p ≤ B.index := by
          rw [hk]
          exact Nat.le_self_pow (by omega) _
        omega
    · intro d hd f x
      have hdiv : d ∣ p := hd.trans (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
        (fun a : A => Subtype.ext (by simp [he])))
      rcases (Nat.dvd_prime hp).mp hdiv with hd1 | hdp
      · subst d
        exact Subsingleton.elim _ _
      subst d
      have hfx : f x ^ p = 1 := by rw [← map_pow, he, map_one]
      have ho : orderOf (f x) ∣ p := orderOf_dvd_of_pow_eq_one hfx
      have hlt : orderOf (f x) < p := by
        have : NeZero p := ⟨hp.ne_zero⟩
        have hle : orderOf (f x) ≤ Nat.card (ZMod p)ˣ := orderOf_le_card
        rw [Nat.card_eq_fintype_card, ZMod.card_units] at hle
        have := hp.pos
        omega
      exact orderOf_eq_one_iff.mp ((Nat.prime_def_lt.mp hp).2 _ hlt ho)
  have hall (x : X) : x ∈ A := hcent.le (Subgroup.mem_centralizer_iff.mpr fun a ha =>
    (Subgroup.mem_center_iff.mp (hc ha) x).symm)
  exact ⟨⟨fun x y => Subgroup.mem_center_iff.mp (hc (hall y)) x⟩⟩

open scoped commutatorElement

private theorem odd_pow_mul {X : Type} [Group X] {x y : X} {p : ℕ} (hp : Odd p)
    (hc : ⁅y, x⁆ ∈ Subgroup.center X) (hy : y ^ p ∈ Subgroup.center X) :
    (x * y) ^ p = x ^ p * y ^ p := by
  let z := ⁅y, x⁆
  have hz (w : X) : Commute w z := Subgroup.mem_center_iff.mp hc w
  have hpow : z ^ p = 1 := by
    rw [(hz y).commutatorElement_pow_left, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hy x).symm
  have aux := comm_power hc
  have hdiv : p ∣ p.choose 2 := by
    obtain ⟨k, hk⟩ := hp
    refine ⟨k, ?_⟩
    rw [Nat.choose_two_right, show p - 1 = k * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _
      (by decide : 0 < 2)]
  obtain ⟨k, hk⟩ := hdiv
  rw [aux, hk, pow_mul, hpow, one_pow, one_mul]

private theorem large_prime_not_normal {X T : Type} [Group X] [Finite X] [Group.IsPerfect X]
    [DivisionRing T] [CharZero T] {n p : ℕ} (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ)
    (hρ : Function.Injective ρ) (hp : p.Prime) (hp' : (n + 1) ^ n + 2 < p)
    (hb : ∀ B : Subgroup X, B.index ≤ (n + 1) ^ n → B = ⊤)
    (N : Subgroup X) [N.Normal] (hc : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ Subgroup.center X)
    (he : ∀ x ∈ N, x ^ p ∈ Subgroup.center X) : N ≤ Subgroup.center X := by
  have hmul (x y : X) (hx : x ∈ N) (hy : y ∈ N) : (x * y) ^ p = x ^ p * y ^ p :=
    odd_pow_mul (hp.odd_of_ne_two (by omega)) (hc y hy x hx) (he y hy)
  let P : Subgroup X :=
    { carrier := {x | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow _⟩
      mul_mem' := by
        rintro x y ⟨hx, hxp⟩ ⟨hy, hyp⟩
        exact ⟨N.mul_mem hx hy, by rw [hmul _ _ hx hy, hxp, hyp, one_mul]⟩
      inv_mem' := by
        rintro x ⟨hx, hxp⟩
        exact ⟨N.inv_mem hx, by rw [inv_pow, hxp, inv_one]⟩ }
  have hpn : P.Normal := by
    constructor
    intro x hx g
    exact ⟨Subgroup.Normal.conj_mem x hx.1 g, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩
  have : IsMulCommutative P := commutative_of_large_prime (ρ.comp P.subtype)
    (hρ.comp P.subtype_injective) hp (by omega) (fun x => Subtype.ext (x.2.2))
  have hP : P ≤ Subgroup.center X := by
    refine central_of_cyclic_actions ρ hρ P hb fun d _ f x => ?_
    have h := Group.Abelianization.commutator_le_ker f
    exact MonoidHom.mem_ker.mp (h (Group.IsPerfect.mem_commutator))
  intro x hx
  rw [← Group.IsPerfect.upperCentralSeries_eq_center X (by decide : (1 + 1 : ℕ) ≠ 0),
    Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  intro y
  rw [← commutatorElement_inv]
  apply (Subgroup.center X).inv_mem
  apply hP
  rw [commutatorElement_def]
  have hyx := Subgroup.Normal.conj_mem x hx y
  refine ⟨N.mul_mem hyx (N.inv_mem hx), ?_⟩
  rw [hmul _ _ hyx (N.inv_mem hx), conj_pow, inv_pow, Subgroup.mem_center_iff.mp (he x hx) y,
    mul_inv_cancel_right, mul_inv_cancel]

private theorem elementary_normal {Y : Type} [Group Y] [Finite Y]
    (K : Subgroup Y) [K.Normal] [Group.IsSolvable K] (hk : K ≠ ⊥) :
    ∃ (p : ℕ) (A : Subgroup Y), p.Prime ∧ A.Normal ∧ A ≠ ⊥ ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ a ∈ A, a ^ p = 1 := by
  classical
  have hex : ∃ m, ∃ C : Subgroup Y, C.Normal ∧ C ≠ ⊥ ∧ C ≤ K ∧ Nat.card C = m :=
    ⟨_, K, inferInstance, hk, le_rfl, rfl⟩
  obtain ⟨C, hcn, hne, hCK, hc⟩ := Nat.find_spec hex
  have hcomm : ⁅C, C⁆ = ⊥ := by
    by_contra h
    have hle := Subgroup.commutator_le_left C C
    have hbound := Nat.find_min' hex ⟨⁅C, C⁆, inferInstance, h, hle.trans hCK, rfl⟩
    have he := Subgroup.eq_of_le_of_card_ge hle (hc ▸ hbound)
    have : Nontrivial C := (Subgroup.nontrivial_iff_ne_bot C).mpr hne
    have : Group.IsSolvable C := Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective hCK)
    have : Group.IsPerfect C := Subgroup.isPerfect_iff.mpr he
    exact Group.IsPerfect.not_isSolvable C inferInstance
  have hab : ∀ a ∈ C, ∀ b ∈ C, Commute a b := fun a ha b hb =>
    (Subgroup.mem_centralizer_iff.mp
      ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm) hb)) a ha
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hne)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let A : Subgroup Y :=
    { carrier := {a | a ∈ C ∧ a ^ p = 1}
      one_mem' := ⟨C.one_mem, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
        exact ⟨C.mul_mem ha hb, by rw [(hab a ha b hb).mul_pow, hap, hbp, one_mul]⟩
      inv_mem' := by
        rintro a ⟨ha, hap⟩
        exact ⟨C.inv_mem ha, by rw [inv_pow, hap, inv_one]⟩ }
  refine ⟨p, A, hp, ?_, ?_, fun a ha b hb => hab a ha.1 b hb.1, fun a ha => ha.2⟩
  · constructor
    intro a ha g
    exact ⟨hcn.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩
  · intro h
    have hmem : (x : Y) ∈ A := ⟨x.2, by
      rw [← hx, ← Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]⟩
    rw [h] at hmem
    exact hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr
      (Subtype.ext (Subgroup.mem_bot.mp hmem))))

-- A perfect finite group of `n × n` matrices without proper subgroups of small index has its
-- soluble normal subgroups in its centre.
public theorem central_solvable_normal (n : ℕ) :
    ∃ c : ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T] (X : Type) [Group X] [Finite X]
      [Group.IsPerfect X] (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ), Function.Injective ρ →
      (∀ B : Subgroup X, B.index ≤ c → B = ⊤) →
      ∀ K : Subgroup X, K.Normal → Group.IsSolvable K → K ≤ Subgroup.center X := by
  let r := (n + 1) ^ n + 2
  obtain ⟨b, hb⟩ := exists_bound_quotient_exponent n r.factorial (Nat.factorial_pos r)
  refine ⟨max ((n + 1) ^ n) b.factorial, fun T _ _ X _ _ _ ρ hρ hmin K hkn hks => ?_⟩
  let q := QuotientGroup.mk' (Subgroup.center X)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have : (K.map q).Normal := hkn.map q hq
  have : Group.IsSolvable (K.map q) := Group.isSolvable_of_surjective (q.subgroupMap_surjective K)
  by_contra h
  have hk : K.map q ≠ ⊥ := fun hke => h (fun a ha => (QuotientGroup.eq_one_iff a).mp
    (Subgroup.mem_bot.mp (hke ▸ (show q a ∈ K.map q from ⟨a, ha, rfl⟩))))
  obtain ⟨p, A, hp, han, hne, hcomm, hpow⟩ := elementary_normal (K.map q) hk
  let N := A.comap q
  have hN : N.Normal := han.comap _
  let g : N →* A := (q.comp N.subtype).codRestrict A (fun x => x.2)
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := hq a
    exact ⟨⟨x, show q x ∈ A from hx.symm ▸ a.2⟩, Subtype.ext hx⟩
  apply hne
  by_cases hsmall : p ≤ r
  · have hcard : Nat.card A ≤ b := by
      refine hb T N (ρ.comp N.subtype) (hρ.comp N.subtype_injective) A g hg fun a => ?_
      obtain ⟨k, he⟩ := Nat.dvd_factorial hp.pos hsmall
      rw [he, pow_mul, show a ^ p = 1 from Subtype.ext (hpow _ a.2), one_pow]
    let f : X →* Equiv.Perm A := (MulAut.toPerm A).comp ((MulAut.conjNormal (H := A)).comp q)
    have ht : f.ker = ⊤ := by
      apply hmin
      rw [Subgroup.index_ker]
      refine f.range.card_le_card_group.trans ?_
      rw [Nat.card_perm]
      exact (Nat.factorial_le hcard).trans (le_max_right _ _)
    have hc : A ≤ Subgroup.center (X ⧸ Subgroup.center X) := by
      intro a ha
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      obtain ⟨x, rfl⟩ := hq y
      have he : f x = 1 := MonoidHom.mem_ker.mp (by rw [ht]; exact Subgroup.mem_top _)
      have hh := congrArg (fun e : Equiv.Perm A => (e ⟨a, ha⟩ : X ⧸ Subgroup.center X)) he
      exact mul_inv_eq_iff_eq_mul.mp hh
    exact eq_bot_iff.mpr (hc.trans (Group.IsPerfect.center_quotient_center_eq_bot X).le)
  · have hc : N ≤ Subgroup.center X := by
      refine large_prime_not_normal ρ hρ hp (lt_of_not_ge hsmall)
        (fun B hB => hmin B (hB.trans (le_max_left _ _))) N ?_ ?_
      · intro x hx y hy
        apply (QuotientGroup.eq_one_iff _).mp
        change q ⁅x, y⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hcomm _ hx _ hy
      · intro x hx
        apply (QuotientGroup.eq_one_iff _).mp
        change q (x ^ p) = 1
        rw [map_pow]
        exact hpow _ hx
    refine eq_bot_iff.mpr fun a ha => ?_
    obtain ⟨x, rfl⟩ := hq a
    exact (QuotientGroup.eq_one_iff x).mpr (hc ha)

-- A surjection of finite groups restricts to a surjection from a subgroup with no proper subgroup
-- still mapping onto the target.
public theorem minimal_lift {X S : Type} [Group X] [Finite X] [Group S]
    (π : X →* S) (hπ : Function.Surjective π) :
    ∃ U : Subgroup X, Function.Surjective (π.comp U.subtype) ∧
      ∀ L : Subgroup U, L.map (π.comp U.subtype) = ⊤ → L = ⊤ := by
  classical
  have hex : ∃ m, ∃ U : Subgroup X, U.map π = ⊤ ∧ Nat.card U = m :=
    ⟨_, ⊤, by rw [Subgroup.map_top, π.range_eq_top_of_surjective hπ], rfl⟩
  obtain ⟨U, hu, hc⟩ := Nat.find_spec hex
  refine ⟨U, MonoidHom.range_eq_top.mp (by rw [MonoidHom.range_comp, Subgroup.range_subtype, hu]),
    fun L hL => ?_⟩
  have hL' : (L.map U.subtype).map π = ⊤ := by rw [Subgroup.map_map]; exact hL
  have hle := Nat.find_min' hex ⟨_, hL', rfl⟩
  rw [Subgroup.card_map_of_injective U.subtype_injective, ← hc] at hle
  exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top]; exact hle)

-- A finite group mapping onto a nonabelian simple group with no proper subgroup mapping onto it is
-- perfect, has soluble kernel, and its proper subgroups have large index.
public theorem minimal_lift_properties {X S : Type} [Group X] [Finite X] [Group S]
    [IsSimpleGroup S] (hs : ¬ Group.IsSolvable S) (π : X →* S) (hπ : Function.Surjective π)
    (hmin : ∀ L : Subgroup X, L.map π = ⊤ → L = ⊤) :
    Group.IsPerfect X ∧ Group.IsSolvable π.ker ∧
      ∀ B : Subgroup X, B ≠ ⊤ → Nat.card S ≤ B.index.factorial := by
  have : Finite S := Finite.of_surjective π hπ
  have hperfect : Group.IsPerfect X := by
    apply Group.isPerfect_def.mpr
    apply hmin
    rw [map_commutator_of_surjective hπ]
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S)).resolve_left (fun h => by
      have := (commutator_eq_bot_iff S).mp h
      exact hs inferInstance)
  have hk : π.ker ≤ frattini X := by
    apply le_iInf
    intro M
    apply le_iInf
    intro hm
    change IsCoatom M at hm
    by_contra hn
    have hlt : M < M ⊔ π.ker := lt_of_le_of_ne le_sup_left (fun h => hn
      ((le_sup_right : π.ker ≤ M ⊔ π.ker).trans h.ge))
    have htop := hm.2 _ hlt
    apply hm.1
    apply hmin
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ (M.map π), Subgroup.comap_map_eq,
      htop, Subgroup.map_top, π.range_eq_top_of_surjective hπ]
  have := frattini_nilpotent (G := X)
  refine ⟨hperfect, Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hk), ?_⟩
  intro B hB
  have hn : (B.normalCore.map π).Normal := Subgroup.Normal.map inferInstance _ hπ
  have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (B.normalCore.map π)).resolve_right
    (fun h => hB (eq_top_iff.mpr ((hmin _ h).ge.trans B.normalCore_le)))
  have hle : B.normalCore ≤ π.ker := by
    intro x hx
    exact Subgroup.mem_bot.mp (hbot ▸ (show π x ∈ B.normalCore.map π from ⟨x, hx, rfl⟩))
  have hidx := Subgroup.index_antitone hle
  rw [Subgroup.index_ker, π.range_eq_top_of_surjective hπ, Subgroup.card_top,
    B.normalCore_eq_ker, Subgroup.index_ker] at hidx
  exact hidx.trans ((Subgroup.card_le_card_group _).trans Nat.card_perm.le)

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
