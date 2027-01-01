/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel

/-!
# A group and its profinite completion can differ in Hopficity

The counterexample below has finite quotients separating its elements. Its completion admits
an endomorphism that is continuous and onto but has nontrivial kernel, whereas the original
group admits no surjective endomorphism with nontrivial kernel.

UnsolvedMath record
UM-00700376 (`KOU-6.30`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Source: Kourovka Notebook, 21st issue, Problem 6.30 (O. V. Mel'nikov) (not read; unverified).
-/

namespace MathlibExt.GroupTheory.ProfiniteCompletionHopfianKourovka6Problem30Wanted

/-- The proposed implication from algebraic to topological Hopficity. For every residually
finite group `G` in which surjectivity of an endomorphism implies injectivity, the same
implication would hold for continuous endomorphisms of the profinite completion of `G`.

Source: Kourovka Notebook, 21st issue, Problem 6.30 (O. V. Mel'nikov) (not read; unverified). -/
@[expose] public def profiniteCompletionHopfian : Prop :=
  ∀ (G : Type) [Group G], Group.ResiduallyFinite G →
    (∀ f : G →* G, Function.Surjective f → Function.Injective f) →
    ∀ f : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
      Function.Surjective f → Function.Injective f

open scoped DirectSum
open ProfiniteGrp.ProfiniteCompletion

noncomputable section

private abbrev R (p : ℕ) := Localization.Away (p : ℤ)
private abbrev A (q : ℕ → ℕ) := ⨁ i, R (q i)

variable {q : ℕ → ℕ}

private def reduce {p m : ℕ} (h : p.Coprime m) : R p →+* ZMod m :=
  IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom (ZMod m))
    (by simpa using (ZMod.isUnit_iff_coprime p m).2 h)

private lemma separated {p r : ℕ} (hr : 1 < r) (h : p.Coprime r) (x : R p)
    (hx : ∀ k : ℕ, reduce (h.pow_right k) x = 0) : x = 0 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : ℤ) x
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt a.natAbs hr
  have hz : (a : ZMod (r ^ k)) = 0 := by
    have e := congrArg (reduce (h.pow_right k)) ha.symm
    simpa [map_mul, hx, algebraMap_int_eq] using e
  have hd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a _).mp hz)
  have ha0 : a = 0 := by
    by_contra hn
    exact (not_le_of_gt hk) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := R p) (p : ℤ) n).mul_right_cancel
  rw [ha, ha0, map_zero, zero_mul]

private abbrev proj (q : ℕ → ℕ) (i : ℕ) : A q →+ R (q i) :=
  DFinsupp.evalAddMonoidHom i

private lemma residual (ho : ∀ i, Odd (q i)) : Group.ResiduallyFinite (Multiplicative (A q)) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  by_contra! hn
  apply hx
  apply Multiplicative.toAdd.injective
  apply DirectSum.ext
  intro i
  apply separated (by decide : 1 < 2) (ho i).coprime_two_right
  intro k
  let g := (reduce ((ho i).coprime_two_right.pow_right k)).toAddMonoidHom.comp (proj q i)
  have hm : Finite (Multiplicative (ZMod (2 ^ k))) :=
    Finite.of_equiv (ZMod (2 ^ k)) Multiplicative.ofAdd
  exact congrArg Multiplicative.toAdd (hn (Multiplicative (ZMod (2 ^ k))) inferInstance hm
    g.toMultiplicative)

private lemma off_diagonal {p r : ℕ} (hp : p.Prime) (h : r.Coprime p)
    (f : R p →+ R r) (x : R p) : f x = 0 := by
  apply separated hp.one_lt h
  intro k
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := R p) (p : ℤ) k
  have e : (p ^ k) • (↑u⁻¹ * x) = x := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
    have hu' : (u : R p) = (p : R p) ^ k := by simpa using hu
    rw [← hu', Units.mul_inv, one_mul]
  rw [← e, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma diagonal {p : ℕ} (f : R p →+ R p) (x : R p) : f x = x * f 1 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : ℤ) x
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := R p) (p : ℤ) n).mul_right_cancel
  rw [mul_right_comm x, ha]
  have e : (p ^ n) • x = a • (1 : R p) := by
    simpa [nsmul_eq_mul, zsmul_eq_mul, algebraMap_int_eq, mul_comm] using ha
  have h := congrArg f e
  rw [map_nsmul, map_zsmul] at h
  simpa [nsmul_eq_mul, zsmul_eq_mul, algebraMap_int_eq, mul_comm] using h

private lemma hopfian (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (f : Multiplicative (A q) →* Multiplicative (A q)) (hf : Function.Surjective f) :
    Function.Injective f := by
  let g : A q →+ A q := AddMonoidHom.toMultiplicative.symm f
  have hs : Function.Surjective g := fun x => by
    obtain ⟨y, hy⟩ := hf (Multiplicative.ofAdd x)
    exact ⟨y.toAdd, congrArg Multiplicative.toAdd hy⟩
  suffices Function.Injective g from fun _ _ h => Multiplicative.toAdd.injective
    (this (congrArg Multiplicative.toAdd h))
  intro x y hxy
  apply DirectSum.ext
  intro i
  let e := DirectSum.of (fun i => R (q i))
  let b := (proj q i).comp g
  let c := b.comp (e i)
  have hb : b = c.comp (proj q i) := by
    apply DirectSum.addHom_ext
    intro j z
    change b (e j z) = c (DirectSum.of (fun i => R (q i)) j z i)
    by_cases h : i = j
    · subst j
      rw [DirectSum.of_eq_same]
      rfl
    rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]
    exact off_diagonal (hp j) ((Nat.coprime_primes (hp i) (hp j)).2 (hi.ne h)) (b.comp (e j)) z
  have formula (z : A q) : (g z) i = z i * c 1 := by
    change b z = _
    rw [hb, AddMonoidHom.comp_apply, diagonal]
    rfl
  let _ : IsDomain (R (q i)) := IsLocalization.Away.isDomain _
    (show (q i : ℤ) ≠ 0 by exact_mod_cast (hp i).ne_zero)
  have hc : c 1 ≠ 0 := by
    obtain ⟨z, hz⟩ := hs (e i 1)
    have hz' := formula z
    rw [hz, show e i 1 i = 1 from DirectSum.of_eq_same i 1] at hz'
    intro h
    exact one_ne_zero (hz'.trans (by rw [h, mul_zero]))
  exact mul_right_cancel₀ hc (by rw [← formula, ← formula, hxy])

section Parts

variable {P : Type} [AddCommGroup P]

private def part (P : Type) [AddCommGroup P] (s : ℕ → Prop) : AddSubgroup P :=
  ⨅ n, ⨅ _ : s n, (n • AddMonoidHom.id P).range

private abbrev D (P : Type) [AddCommGroup P] := part P Odd
private abbrev C (P : Type) [AddCommGroup P] := part P (fun n => ∃ k : ℕ, n = 2 ^ k)

private lemma mem_part {s : ℕ → Prop} {x : P} :
    x ∈ part P s ↔ ∀ n, s n → ∃ y, n • y = x := by
  simp only [part, AddSubgroup.mem_iInf, AddMonoidHom.mem_range, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply]

private lemma map_part {s : ℕ → Prop} {x : P} (f : P →+ P) (hx : x ∈ part P s) :
    f x ∈ part P s := by
  refine mem_part.mpr fun n hn => ?_
  obtain ⟨y, rfl⟩ := mem_part.mp hx n hn
  exact ⟨f y, (map_nsmul f n y).symm⟩

private lemma bezout {m n : ℕ} (h : m.Coprime n) (x : P) :
    m • (m.gcdA n • x) + n • (m.gcdB n • x) = x := by
  have e := congrArg (fun a : ℤ => a • x) (Nat.gcd_eq_gcd_ab m n).symm
  simpa only [add_smul, mul_smul, natCast_zsmul, h.gcd_eq_one, one_smul] using e

private lemma parts_disjoint (h : ∀ x : P, (∀ n : ℕ, n ≠ 0 → ∃ y, n • y = x) → x = 0) :
    Disjoint (D P) (C P) := by
  apply AddSubgroup.disjoint_def.mpr
  intro x hx hx'
  apply h x
  intro n hn
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨a, ha⟩ := mem_part.mp hx' _ ⟨k, rfl⟩
  obtain ⟨b, hb⟩ := mem_part.mp hx _ hm
  refine ⟨m.gcdA (2 ^ k) • a + m.gcdB (2 ^ k) • b, ?_⟩
  rw [smul_add, smul_comm _ (m.gcdA _), smul_comm _ (m.gcdB _),
    mul_smul, smul_comm _ m, ha, mul_smul, hb, smul_comm _ m, smul_comm _ (2 ^ k)]
  exact bezout (hm.coprime_two_right.pow_right k) x

private lemma splitParts [TopologicalSpace P] [IsTopologicalAddGroup P] [CompactSpace P]
    [T2Space P] (x : P) : ∃ y : D P, x - y.val ∈ C P := by
  let B (m : ℕ) := Set.range (fun y : P => m • y)
  let t (i : {m : ℕ // Odd m} × ℕ) := B i.1.val ∩ (fun y => x - y) ⁻¹' B (2 ^ i.2)
  have hB (m : ℕ) : IsClosed (B m) := (isCompact_range (continuous_const_smul m)).isClosed
  have hclosed (i) : IsClosed (t i) :=
    (hB _).inter ((hB _).preimage (continuous_const.sub continuous_id))
  have hex (i) : (t i).Nonempty := by
    obtain ⟨⟨m, hm⟩, k⟩ := i
    refine ⟨m • (m.gcdA (2 ^ k) • x), ⟨_, rfl⟩, m.gcdB (2 ^ k) • x, ?_⟩
    exact eq_sub_of_add_eq' (bezout (hm.coprime_two_right.pow_right k) x)
  have hmono {a b : ℕ} (hab : a ∣ b) : B b ⊆ B a := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := hab
    exact ⟨c • z, (mul_smul a c z).symm⟩
  have hdir : Directed (· ⊇ ·) t := by
    rintro ⟨⟨m, hm⟩, i⟩ ⟨⟨n, hn⟩, j⟩
    refine ⟨(⟨m * n, hm.mul hn⟩, i + j), ?_, ?_⟩
    · exact fun _ hz => ⟨hmono (dvd_mul_right m n) hz.1,
        hmono (pow_dvd_pow 2 (Nat.le_add_right i j)) hz.2⟩
    · exact fun _ hz => ⟨hmono (dvd_mul_left n m) hz.1,
        hmono (pow_dvd_pow 2 (Nat.le_add_left j i)) hz.2⟩
  have : Nonempty {m : ℕ // Odd m} := ⟨⟨1, odd_one⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hdir hex (fun i => (hclosed i).isCompact) hclosed
  rw [Set.mem_iInter] at hy
  refine ⟨⟨y, mem_part.mpr fun m hm => (hy (⟨m, hm⟩, 0)).1⟩, mem_part.mpr ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (hy (⟨1, odd_one⟩, k)).2

private lemma odd_bijective [TopologicalSpace P] [IsTopologicalAddGroup P] [CompactSpace P]
    [T2Space P] (hd : Disjoint (D P) (C P)) {m : ℕ} (hm : Odd m) :
    Function.Bijective (fun x : D P => m • x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply AddSubgroup.disjoint_def.mp hd ((D P).sub_mem x.property y.property)
    refine mem_part.mpr ?_
    rintro _ ⟨k, rfl⟩
    have h0 : m • (x.val - y.val) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have e := bezout (hm.coprime_two_right.pow_right k) (x.val - y.val)
    rw [smul_comm m, h0, smul_zero, zero_add] at e
    exact ⟨_, e⟩
  · intro x
    obtain ⟨z, hz⟩ := mem_part.mp x.property m hm
    obtain ⟨y, hy⟩ := splitParts z
    refine ⟨y, Subtype.ext (Eq.symm (sub_eq_zero.mp ?_))⟩
    apply AddSubgroup.disjoint_def.mp hd ((D P).sub_mem x.property (m • y).property)
    have he := (C P).nsmul_mem hy m
    rw [smul_sub, hz] at he
    exact he

variable [TopologicalSpace P] [IsTopologicalAddGroup P] [CompactSpace P] [T2Space P]

private lemma prescribe (hd : Disjoint (D P) (C P)) {p : ℕ} (hp : Odd p) (b : D P) :
    ∃! v : R p →+ D P, v 1 = b := by
  let _ : Module ℤ (R p) := (inferInstance : Algebra ℤ (R p)).toModule
  let a := Algebra.linearMap ℤ (R p)
  let g := LinearMap.toSpanSingleton ℤ (D P) b
  have hu (x : Submonoid.powers (p : ℤ)) : IsUnit (algebraMap ℤ (Module.End ℤ (D P)) x) := by
    obtain ⟨x, k, rfl⟩ := x
    change IsUnit (algebraMap ℤ (Module.End ℤ (D P)) ((p : ℤ) ^ k))
    rw [map_pow]
    apply IsUnit.pow
    rw [Module.End.isUnit_iff]
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Module.algebraMap_end_apply, natCast_zsmul] using odd_bijective hd hp
  let v := IsLocalizedModule.lift (Submonoid.powers (p : ℤ)) a g hu
  refine ⟨v.toAddMonoidHom, ?_, ?_⟩
  · have he : a 1 = 1 := map_one (algebraMap ℤ (R p))
    change v 1 = b
    rw [← he, show v (a 1) = g 1 from IsLocalizedModule.lift_apply _ _ _ _ _]
    exact one_smul ℤ b
  · intro w hw
    let w' : R p →ₗ[ℤ] D P :=
      { w with
        map_smul' := by
          intro n x
          exact (congrArg w (int_smul_eq_zsmul (inferInstance : Module ℤ (R p)) n x)).trans
            (map_zsmul w n x) }
    have he : v = w' := by
      apply IsLocalizedModule.lift_unique
      apply LinearMap.ext
      intro n
      change w (algebraMap ℤ (R p) n) = n • b
      rw [← hw]
      simpa [algebraMap_int_eq, zsmul_eq_mul] using map_zsmul w n 1
    exact congrArg LinearMap.toAddMonoidHom he.symm

private lemma shift (hd : Disjoint (D P) (C P)) (ho : ∀ i, Odd (q i)) (ι : A q →+ P)
    (hi : DenseRange ι) (hne : ι (DirectSum.of (fun i => R (q i)) 0 1) ∉ C P) :
    ∃ g : A q →+ P, ∀ f : P →+ P, Continuous f → (∀ x, f (ι x) = g x) →
      Function.Surjective f ∧ ¬ Function.Injective f := by
  let e := DirectSum.of (fun i => R (q i))
  choose y hy using fun i => splitParts (ι (e i 1))
  let s : ℕ → D P := fun i => Nat.casesOn i 0 y
  choose v hv using fun i => (prescribe hd (ho i) (s i - y i)).exists
  refine ⟨ι + DirectSum.toAddMonoid (fun i => (D P).subtype.comp (v i)), ?_⟩
  intro f hf he
  have hfe (i) (x : R (q i)) : f (ι (e i x)) = ι (e i x) + (v i x).val := by
    rw [he, AddMonoidHom.add_apply, DirectSum.toAddMonoid_of]
    rfl
  let F : D P →+ D P := (f.comp (D P).subtype).codRestrict (D P)
    (fun x => map_part f x.property)
  have step (i : ℕ) : F (y i) = s i := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply AddSubgroup.disjoint_def.mp hd ((D P).sub_mem (F (y i)).property (s i).property)
    have h := (C P).sub_mem (hy i) (map_part f (hy i))
    rw [map_sub, hfe, hv] at h
    change ι (e i 1) - (y i).val - (ι (e i 1) + ((s i).val - (y i).val) - f (y i).val) ∈ C P at h
    change f (y i).val - (s i).val ∈ C P
    convert h using 1
    abel
  have hits (i) (x : R (q i)) : (v i x).val ∈ f.range := by
    obtain ⟨w, hw⟩ := (prescribe hd (ho i) (y i - y (i + 1))).exists
    have eq : F.comp w = v i := by
      apply (prescribe hd (ho i) (s i - y i)).unique _ (hv i)
      rw [AddMonoidHom.comp_apply, hw, map_sub, step, step]
    exact ⟨(w x).val, congrArg (fun u : R (q i) →+ D P => (u x).val) eq⟩
  constructor
  · intro z
    apply hi.induction_on (p := fun a => a ∈ f.range) z (isCompact_range hf).isClosed
    intro a
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero]; exact f.range.zero_mem
    | of i x =>
      have h : f (ι (e i x)) ∈ f.range := ⟨_, rfl⟩
      rw [hfe] at h
      simpa using f.range.sub_mem h (hits i x)
    | add a b ha hb => rw [map_add]; exact f.range.add_mem ha hb
  · intro hinj
    have h0 : (y 0).val = 0 := hinj ((show f (y 0).val = 0 from
      congrArg Subtype.val (step 0)).trans (map_zero f).symm)
    exact hne (by simpa [h0] using hy 0)

end Parts

private lemma extend (G : GrpCat.{0}) (P : ProfiniteGrp.{0}) (g : G →* P) :
    ∃ f : completion G →ₜ* P, ∀ x, f (etaFn G x) = g x := by
  let a := GrpCat.ofHom (X := G) (Y := P) g
  exact ⟨(lift (G := G) (P := P) a).hom,
    fun x => CategoryTheory.congr_fun (lift_eta (G := G) (P := P) a) x⟩

private lemma not_double {X : Type} [AddCommGroup X] (r : X →+ ZMod 2) {x : X} (hx : r x ≠ 0)
    (y : completion (GrpCat.of (Multiplicative X))) :
    y ^ 2 ≠ etaFn (GrpCat.of (Multiplicative X)) (Multiplicative.ofAdd x) := by
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv _ Multiplicative.ofAdd
  let B := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
  obtain ⟨t, ht⟩ := extend (GrpCat.of (Multiplicative X)) B r.toMultiplicative
  intro he
  have hz := (map_pow t y 2).symm.trans ((congrArg t he).trans (ht (Multiplicative.ofAdd x)))
  apply hx
  let b : ZMod 2 := Multiplicative.toAdd (α := ZMod 2) (t y)
  have he' : (2 : ℕ) • b = r x := congrArg (Multiplicative.toAdd (α := ZMod 2)) hz
  rw [← he', nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma counterexample (ho : ∀ i, Odd (q i)) :
    ∃ f : completion (GrpCat.of (Multiplicative (A q))) →ₜ*
        completion (GrpCat.of (Multiplicative (A q))),
      Function.Surjective f ∧ ¬ Function.Injective f := by
  let G := GrpCat.of (Multiplicative (A q))
  let P := completion G
  have comm (x y : P) : x * y = y * x := by
    apply (denseRange G).induction_on₂ (p := fun a b => a * b = b * a) _ _ x y
    · exact isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
    · intro a b
      exact congrArg (etaFn G) (mul_comm (G := Multiplicative (A q)) a b)
  let _ : CommGroup P := { P.group with mul_comm := comm }
  let ι : A q →+ Additive P := MonoidHom.toAdditiveRight (α := A q) (β := P) (eta G).hom
  have hd : Disjoint (D (Additive P)) (C (Additive P)) := by
    apply parts_disjoint
    intro x hx
    apply Additive.toMul.injective
    apply Subtype.ext
    funext N
    let Q := G ⧸ N.toSubgroup
    obtain ⟨y, hy⟩ := hx (Nat.card Q) Nat.card_pos.ne'
    rw [← hy]
    exact pow_card_eq_one' (G := Q) (x := y.toMul.val N)
  have hne : ι (DirectSum.of (fun i => R (q i)) 0 1) ∉ C (Additive P) := by
    intro h
    obtain ⟨y, hy⟩ := mem_part.mp h 2 ⟨1, pow_one 2 |>.symm⟩
    let r := (reduce (ho 0).coprime_two_right).toAddMonoidHom.comp (proj q 0)
    have hr : r (DirectSum.of (fun i => R (q i)) 0 1) ≠ 0 := by
      change reduce (ho 0).coprime_two_right (DirectSum.of (fun i => R (q i)) 0 1 0) ≠ 0
      rw [DirectSum.of_eq_same, map_one]
      exact one_ne_zero
    exact not_double r hr y.toMul (congrArg Additive.toMul hy)
  obtain ⟨g, hg⟩ := shift hd ho ι (denseRange G) hne
  obtain ⟨F, hF⟩ := extend G P g.toMultiplicativeLeft
  let f := F.toMonoidHom.toAdditive
  have hf : Function.Surjective f ∧ ¬ Function.Injective f :=
    hg f F.continuous fun x => congrArg Additive.ofMul (hF (Multiplicative.ofAdd x))
  exact ⟨F, hf⟩

/-- In some residually finite group, every endomorphism with full image has trivial kernel.
On its profinite completion, a continuous endomorphism can have both full image and nontrivial
kernel.

Source: Kourovka Notebook, 21st issue, Problem 6.30 (O. V. Mel'nikov) (not read; unverified).
Resolution: M. Brescia, E. Ingrosso and M. Trombetti, *Hopficity of profinite completions of
abelian groups*, arXiv:2607.19193 (2026), example following the Main Theorem (not read; unverified).
-/
public theorem profiniteCompletionHopfian_refuted : ¬ profiniteCompletionHopfian := by
  intro h
  obtain ⟨q, hq, hp⟩ := Nat.exists_strictMono_subsequence
    (P := fun p => Nat.Prime p ∧ Odd p) fun n => by
      obtain ⟨p, hn, hprime⟩ := Nat.exists_infinite_primes (n + 3)
      exact ⟨p, by omega, hprime, hprime.odd_of_ne_two (by omega)⟩
  have ho := fun i => (hp i).2
  obtain ⟨f, hf, hn⟩ := counterexample ho
  exact hn (h _ (residual ho) (hopfian (fun i => (hp i).1) hq.injective) f hf)

end

end MathlibExt.GroupTheory.ProfiniteCompletionHopfianKourovka6Problem30Wanted
