/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.NumberField.RayClass.ExactSequence

/-!
# The two rational ray groups with finite modulus five

Since the rational field has class number one, residue and sign data surject onto its
ray group of classes. The only identifications come from the two integral units. With
the real place present the sign can be used to select a unique positive representative;
without it we must identify the two opposite nonzero residues.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open NumberField NumberField.Modulus
open scoped nonZeroDivisors

private abbrev O := 𝓞 ℚ
private abbrev U := (ZMod 5)ˣ
private abbrev Places := Finset (RealPlace ℚ)
private def modFive (s : Places) : Modulus ℚ :=
  ⟨⟨Ideal.span {(5:O)},mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ideal.span_singleton_eq_bot.not.mpr (by norm_num))⟩,s⟩
private def rr (s : Places) : (O ⧸ ((modFive s).finitePart : Ideal O)) ≃+* ZMod 5 :=
  (Ideal.quotientEquiv _ (Ideal.span {(5:ℤ)}) Rat.ringOfIntegersEquiv (by
    change _=Ideal.map _ (Ideal.span {(5:O)})
    rw [Ideal.map_span,Set.image_singleton,map_ofNat])).trans
      (Int.quotientSpanNatEquivZMod 5)
private def ru (s : Places) := Units.mapEquiv (rr s).toMulEquiv
private abbrev tau (s : Places) := residueSignToRayClassGroup (modFive s)
private def phi (s : Places) : U →* RayClassGroup (modFive s) :=
  (tau s).comp ((1 : U →* (modFive s).infinitePart → Multiplicative (ZMod 2)).prod
    (ru s).symm.toMonoidHom)
private def negData (s : Places) := integralUnitsToResidueSign (modFive s) (-1)
private lemma negResidue (s : Places) : (ru s) (negData s).2= -1 := by
  rw [negData,integralUnitsToResidueSign_apply,residueSignMap_apply,finiteResidueMap_apply_of_div_eq
    (modFive s) _ (-1:O) 1 (by simp) (by simp)
      (by simp [integralUnitsToRayElements,integralUnitsToFieldUnits])]
  apply Units.ext; simp [ru]
private lemma negSign (s : Places) (w : (modFive s).infinitePart) : (negData s).1 w≠1 := by
  rw [negData,integralUnitsToResidueSign_apply]; change signAtRealPlace _ _ ≠ 1
  rw [ne_eq,signAtRealPlace_apply_eq_one_iff]; change ¬0<InfinitePlace.embedding_of_isReal _ (-1:ℚ)
  simp
private lemma tsur (s : Places) : Function.Surjective (tau s) := by
  let : IsPrincipalIdealRing O := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  have c := card_classGroup_eq_one (R := O)
  have sub : Subsingleton (ClassGroup O) := Fintype.card_le_one_iff_subsingleton.mp c.le
  intro y; change y∈(tau s).range
  rw [← MonoidHom.mulExact_iff.mp
    (residueSignToRayClassGroup_mulExact_rayClassToClassGroup (modFive s))]
  exact Subsingleton.elim _ _
private lemma negKer (s : Places) : tau s (negData s)=1 := by
  change negData s ∈ (tau s).ker; rw [residueSignToRayClassGroup_ker]; exact ⟨-1,rfl⟩
private lemma signs (u : Oˣ) : u=1 ∨ u= -1 := by
  have h := Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv.toRingHom)
  rcases h with h|h
  · left; apply Units.ext; apply Rat.ringOfIntegersEquiv.injective; simpa using h
  · right; apply Units.ext; apply Rat.ringOfIntegersEquiv.injective; simpa using h
private lemma sur (s : Places) : Function.Surjective (phi s) := by
  classical
  intro y; obtain ⟨⟨v,z⟩,rfl⟩ := tsur s y
  by_cases hv : v=1
  · subst v; exact ⟨ru s z,by
    change tau s (1,(ru s).symm (ru s z)) = _; rw [MulEquiv.symm_apply_apply]⟩
  have vneg : v=(negData s).1 := by
    obtain ⟨w,hw⟩ : ∃ w, v w≠1 := by simpa [funext_iff] using hv
    funext i; obtain rfl : w=i := Subsingleton.elim _ _
    exact (by decide : ∀ a b : Multiplicative (ZMod 2), a≠1 → b≠1 → a=b) _ _ hw (negSign s _)
  refine ⟨ru s (z/(negData s).2),?_⟩
  change tau s (1,(ru s).symm (ru s (z/(negData s).2))) = tau s (v,z)
  rw [MulEquiv.symm_apply_apply]; conv_lhs => rw [← mul_one (tau s _),← negKer s,← map_mul]
  congr 1; ext <;> simp [vneg]
private lemma ker (s : Places) (x : U) : phi s x=1 ↔ x=1 ∨ (s=∅ ∧ x= -1) := by
  classical
  change (1,(ru s).symm x)∈(tau s).ker ↔ _; rw [residueSignToRayClassGroup_ker]
  constructor
  · rintro ⟨u,e⟩; rcases signs u with rfl|rfl
    · left; have h := congrArg Prod.snd e; simp only [map_one] at h
      exact (ru s).symm.injective (by simpa using h.symm)
    · right; change negData s=(1,(ru s).symm x) at e
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun w hw ↦
        negSign s ⟨w,hw⟩ (congrFun (congrArg Prod.fst e) _)),?_⟩
      rw [← negResidue s,e]; simp
  · rintro (rfl|⟨rfl,rfl⟩)
    · exact ⟨1,by simp⟩
    · refine ⟨-1,?_⟩; apply Prod.ext
      · funext i; exact (Finset.notMem_empty _ i.prop).elim
      · apply (ru _).injective; rw [MulEquiv.apply_symm_apply]; exact negResidue _

private def u2 : U := ⟨2,3,by decide,by decide⟩
private def u3 : U := ⟨3,2,by decide,by decide⟩
private lemma marked (s : Places) (n : ℕ) (small : n = 2 ∨ n = 3) (z : U) (ez : z.val = n) :
    ∃ x : rayElements (modFive s), ((x:ℚˣ):ℚ)=n ∧ rayElementClassMap (modFive s) x=phi s z := by
  have pos : 0<n := by omega
  let a : ℚˣ := Units.mk0 n (by exact_mod_cast pos.ne')
  have mem : a∈rayElements (modFive s) := by
    apply mem_rayElements_of_valuation_eq_one; intro v hv
    change v.valuation ℚ (n:ℚ)=1
    rw [show (n:ℚ)=algebraMap O ℚ (n:O) by simp, v.valuation_eq_one_iff_notMem]
    intro h; have five : (5:O)∈v.asIdeal := hv (Ideal.subset_span (by simp))
    have cop : IsCoprime (n:O) 5 := by
      rcases small with rfl|rfl
      · exact ⟨3,-1,by norm_num⟩
      · exact ⟨2,-1,by norm_num⟩
    obtain ⟨r,t,e⟩ := cop
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ v.asIdeal.add_mem
      (v.asIdeal.mul_mem_left r h) (v.asIdeal.mul_mem_left t five)))
  let x : rayElements (modFive s) := ⟨a,mem⟩
  refine ⟨x,rfl,?_⟩; rw [← residueSignToRayClassGroup_residueSignMap]
  change tau s (infiniteSignMap _ x,finiteResidueMap _ x)=tau s (1,(ru s).symm z)
  congr 1; apply Prod.ext
  · funext w; apply (signAtRealPlace_apply_eq_one_iff ..).mpr
    change 0 < InfinitePlace.embedding_of_isReal _ (n:ℚ); rw [map_natCast]; positivity
  · have un : IsUnit (Ideal.Quotient.mk ((modFive s).finitePart : Ideal O) (n:O)) := by
      apply (isUnit_map_iff (rr s).toMulEquiv _).mp; change IsUnit (rr s _)
      rw [map_natCast,map_natCast,← ez]; exact z.isUnit
    rw [finiteResidueMap_apply_of_div_eq _ _ (n:O) 1 un (by simp) (by simp [x,a])]
    apply (ru s).injective; apply Units.ext; change rr s _=_
    simp [ru,ez,IsUnit.unit_spec]

/-- **Adding infinity to the rational ray modulus five doubles the ray class number.**
For finite modulus five alone the ray class group is the unit group modulo five up to
sign. The classes of the ideals $(1)$ and $(2)$ are its two distinct elements. Adding
the real place gives the full four-element unit group. The ideal $(2/3)$ is trivial in
the former group and nontrivial in the latter.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 21,
Example 21.6, p. 4, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes21.pdf>.
This computes the ray class groups, not the associated class fields. -/
theorem ray_classes_at_five_with_and_without_infinity :
    ∃ m n : Modulus ℚ, (m.finitePart : Ideal (𝓞 ℚ))=Ideal.span {(5 : 𝓞 ℚ)} ∧
      (n.finitePart : Ideal (𝓞 ℚ))=Ideal.span {(5 : 𝓞 ℚ)} ∧ m.infinitePart=∅ ∧
      n.infinitePart={⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩} ∧
      Nonempty (RayClassGroup m ≃* (ZMod 5)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 5)ˣ)) ∧
      Nonempty (RayClassGroup n ≃* (ZMod 5)ˣ) ∧ Nat.card (RayClassGroup m)=2 ∧
      Nat.card (RayClassGroup n)=4 ∧
      (∃ x : rayElements m, ((x:ℚˣ):ℚ)=2 ∧ rayElementClassMap m x≠1 ∧
        ∀ c : RayClassGroup m, c=1 ∨ c=rayElementClassMap m x) ∧
      (∃ x : rayElements m, ((x:ℚˣ):ℚ)=2/3 ∧ rayElementClassMap m x=1) ∧
      ∃ x : rayElements n, ((x:ℚˣ):ℚ)=2/3 ∧ rayElementClassMap n x≠1 := by
  classical
  let s : Places := ∅; let t : Places := {⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩}
  have tn : t≠∅ := Finset.singleton_ne_empty _
  have eq : (phi s).ker=Subgroup.zpowers (-1:U) := by
    apply le_antisymm
    · intro x hx; rcases (ker s x).mp hx with rfl|⟨_,rfl⟩
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    · apply Subgroup.zpowers_le.mpr; exact (ker s _).mpr (Or.inr ⟨rfl,rfl⟩)
  let e := (QuotientGroup.quotientKerEquivOfSurjective (phi s) (sur s)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq eq)
  have inj : Function.Injective (phi t) := (injective_iff_map_eq_one (phi t)).mpr (fun x hx ↦ by
    rcases (ker t x).mp hx with h|⟨bad,_⟩
    · exact h
    · contradiction)
  let en := (MulEquiv.ofBijective (phi t) ⟨inj,sur t⟩).symm
  have c4 : Nat.card U=4 := by rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card (RayClassGroup (modFive s))=2 := by
    rw [Nat.card_congr e.toEquiv,← Subgroup.index_eq_card,Subgroup.index_eq_card_div,c4,
      Nat.card_zpowers,show orderOf (-1:U)=2 from orderOf_eq_prime (by decide) (by decide)]
  refine ⟨modFive s,modFive t,rfl,rfl,rfl,rfl,⟨e⟩,⟨en⟩,c2,
    (Nat.card_congr en.toEquiv).trans c4,?_,?_,?_⟩
  · obtain ⟨x,val,cl⟩ := marked s 2 (Or.inl rfl) u2 rfl
    refine ⟨x,val,cl ▸ (fun h ↦ ?_),fun c ↦ ?_⟩
    · rcases (ker s _).mp h with a|⟨_,a⟩ <;> revert a <;> decide
    · obtain ⟨y,rfl⟩ := sur s c; rw [cl]
      have h := (by decide : ∀ y : U, y=1 ∨ y= -1 ∨ y=u2 ∨ y=(-1)*u2) y
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl (map_one _)
      · exact Or.inl ((ker s _).mpr (Or.inr ⟨rfl,rfl⟩))
      · exact Or.inr rfl
      · right; rw [map_mul,(ker s (-1)).mpr (Or.inr ⟨rfl,rfl⟩)]; exact one_mul ((phi s) u2)
  · obtain ⟨x,vx,cx⟩ := marked s 2 (Or.inl rfl) u2 rfl
    obtain ⟨y,vy,cy⟩ := marked s 3 (Or.inr rfl) u3 rfl
    refine ⟨x/y,by rw [Subgroup.coe_div,Units.val_div_eq_div_val,vx,vy]; norm_num,?_⟩
    rw [map_div,cx,cy,← map_div]; exact (ker s _).mpr (Or.inr ⟨rfl,by decide⟩)
  · obtain ⟨x,vx,cx⟩ := marked t 2 (Or.inl rfl) u2 rfl
    obtain ⟨y,vy,cy⟩ := marked t 3 (Or.inr rfl) u3 rfl
    refine ⟨x/y,by rw [Subgroup.coe_div,Units.val_div_eq_div_val,vx,vy]; norm_num,?_⟩
    rw [map_div,cx,cy,← map_div,← map_one (phi t)]; exact fun h ↦ (by decide : u2/u3≠1) (inj h)

end MathlibExt.NumberTheory
