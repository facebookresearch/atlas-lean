/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.SiteRings
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Idempotents
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticCohomology

/-!
# Descent for the structure presheaf of the crystalline prismatic site

For prime `p` and a scheme `X` over `F_p`, the structure presheaf of its crystalline prismatic site
is a sheaf (`isSheaf_structurePresheaf`) and its Čech complexes for covers are exact in positive
degrees (`good_structurePresheaf`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Finset
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite

namespace MathlibExt.CrystallineComparison.Internal

namespace FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Exactness from exactness modulo `p`.** For additive maps between three `FrobRing`s with zero
composite, exactness at the middle term modulo `p` implies exactness there. -/
private theorem exists_of_exact_mod {A B C : FrobRing p} (d₁ : A →+ B) (d₂ : B →+ C)
    (h : ∀ x, d₂ (d₁ x) = 0) (hex : ∀ x, (p : C) ∣ d₂ x → ∃ y, (p : B) ∣ x - d₁ y) (x : B)
    (hx : d₂ x = 0) : ∃ y, d₁ y = x := by
  have hmul {A' B' : FrobRing p} (d : A' →+ B') (n : ℕ) (a : A') :
      d ((p : A') ^ n * a) = (p : B') ^ n * d a := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have hmul1 {A' B' : FrobRing p} (d : A' →+ B') (a : A') : d ((p : A') * a) = (p : B') * d a := by
    have h1 := hmul d 1 a
    rwa [pow_one, pow_one] at h1
  have hstep (u : {u : B // d₂ u = 0}) : ∃ (y : A) (u' : {u : B // d₂ u = 0}),
      (u : B) = d₁ y + p * u' := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨y, z, hz⟩ := hex u (by rw [hu]; exact dvd_zero _)
    refine ⟨y, ⟨z, C.torsionFree _ ?_⟩, by rw [← hz]; ring⟩
    rw [← hmul1, ← hz, map_sub, hu, h, sub_zero]
  choose a r har using hstep
  let U : ℕ → {u : B // d₂ u = 0} := fun n => r^[n] ⟨x, hx⟩
  let S : ℕ → A := fun n => ∑ i ∈ range n, (p : A) ^ i * a (U i)
  have hSs (n : ℕ) : S (n + 1) = S n + (p : A) ^ n * a (U n) := sum_range_succ _ _
  have hS (n : ℕ) : x - d₁ (S n) = (p : B) ^ n * U n := by
    induction n with
    | zero =>
      have h0 : S 0 = 0 := sum_range_zero _
      rw [h0, map_zero, sub_zero, pow_zero, one_mul]
      rfl
    | succ n ih =>
      have h1 : (U n : B) = d₁ (a (U n)) + p * (U (n + 1) : B) := by
        have h2 : U (n + 1) = r (U n) := Function.iterate_succ_apply' _ _ _
        rw [h2]
        exact har _
      rw [hSs, map_add, hmul, ← sub_sub, ih]
      nth_rewrite 1 [h1]
      ring
  obtain ⟨y, hy⟩ := A.exists_limit S fun n => ⟨-a (U n), by rw [hSs]; ring⟩
  refine ⟨y, B.eq_of_dvd_sub fun n => ?_⟩
  obtain ⟨w, hw⟩ := hy n
  have h1 : d₁ y = d₁ (S n) - (p : B) ^ n * d₁ w := by
    rw [← hmul, ← hw, map_sub]
    abel
  refine ⟨-d₁ w - U n, ?_⟩
  rw [h1, mul_sub, ← hS]
  ring

/-- A morphism of `FrobRing`s which is injective modulo `p` is injective. -/
private theorem Hom.injective_of_bar {A B : FrobRing p} (f : Hom A B)
    (h : Function.Injective f.bar) : Function.Injective f := by
  have hdvd {x : A} (hx : (p : B) ∣ f x) : (p : A) ∣ x := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd] at hx ⊢
    exact h ((Hom.bar_mk f x).trans (hx.trans (map_zero _).symm))
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine A.eq_zero_of_dvd fun n => ?_
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih
    rw [map_mul, map_pow, map_natCast] at hx
    have h2 : f y = 0 :=
      (isLeftRegular_of_non_zero_divisor (p : B) B.torsionFree).pow n (hx.trans (mul_zero _).symm)
    obtain ⟨z, rfl⟩ := hdvd (x := y) (by rw [h2]; exact dvd_zero _)
    exact ⟨z, by rw [pow_succ, mul_assoc]⟩

end FrobRing

namespace SiteRings

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p}

private theorem bar_mor_comp {P Q T : Obj p X} (f : P ⟶ Q) (g : Q ⟶ T) (x : Bar p (rg T)) :
    (mor (f ≫ g)).bar x = (mor f).bar ((mor g).bar x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

section Cech

variable {X₀ : Obj p X} (N : Nerve X₀)

/-- The Čech differential on rings. -/
private def dRing (a : ℕ) : rg (N.obj a) →+ rg (N.obj (a + 1)) :=
  ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • (mor (N.map j.succAbove)).toAlg.toRingHom.toAddMonoidHom

private theorem dRing_apply (a : ℕ) (x : rg (N.obj a)) :
    dRing N a x = ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • mor (N.map j.succAbove) x := by
  rw [dRing, AddMonoidHom.finsetSum_apply]
  rfl

/-- The Čech differential modulo `p`. -/
private def dBar (a : ℕ) : Bar p (rg (N.obj a)) →+ Bar p (rg (N.obj (a + 1))) :=
  ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • (mor (N.map j.succAbove)).bar.toAddMonoidHom

private theorem dBar_apply (a : ℕ) (x : Bar p (rg (N.obj a))) :
    dBar N a x = ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • (mor (N.map j.succAbove)).bar x := by
  rw [dBar, AddMonoidHom.finsetSum_apply]
  rfl

private theorem dBar_red (a : ℕ) (x : rg (N.obj a)) : dBar N a ((rg (N.obj a)).red x) =
    (rg (N.obj (a + 1))).red (dRing N a x) := by
  rw [dBar_apply, dRing_apply, map_sum]
  exact sum_congr rfl fun j _ => (map_zsmul (rg (N.obj (a + 1))).red _ _).symm

/-- Sections of the structure presheaf. -/
private def sec (P : Obj p X) : rg P ≃+ (structurePresheaf p X).obj (op P) :=
  (AddEquiv.ulift.symm : P.ring ≃+ ULift.{1} P.ring)

private theorem map_sec {P Q : Obj p X} (f : P ⟶ Q) (x : rg Q) :
    (structurePresheaf p X).map f.op (sec Q x) = sec P (mor f x) := rfl

private theorem cd_sec (a : ℕ) (x : rg (N.obj a)) :
    N.cd (structurePresheaf p X) a (sec _ x) = sec _ (dRing N a x) := by
  rw [N.cd_apply, dRing_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_sec]

private theorem dRing_dRing (a : ℕ) (x : rg (N.obj a)) : dRing N (a + 1) (dRing N a x) = 0 := by
  apply (sec (N.obj (a + 1 + 1))).injective
  rw [← cd_sec, ← cd_sec, N.cd_cd, map_zero]

end Cech

section Cover

variable {V U : Obj p X} (v : V ⟶ U) (hv : Cov v)

/-- The fibre powers of a cover. -/
private abbrev powN : Nerve V := (coverData p X).nerve v hv

/-- The map from the fibre powers to the base. -/
private def powBase (a : ℕ) : (powN v hv).obj a ⟶ U := (FibPow.all v (fibProd v hv) a).base

private theorem π_powBase (a : ℕ) (j : Fin (a + 1)) : (powN v hv).π a j ≫ v = powBase v hv a :=
  Nerve.ofFibProd_base v (fibProd v hv) a j

private theorem map_powBase {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) :
    (powN v hv).map θ ≫ powBase v hv b = powBase v hv a := by
  rw [← π_powBase v hv b 0, ← Category.assoc, Nerve.map_π, π_powBase]

/-- The fibre product describing the next power. -/
private abbrev powStep (a : ℕ) : FibProd v (powBase v hv a) := Nerve.step v (fibProd v hv) a

private theorem powStep_flat (a : ℕ) : IsFlatProd (powStep v hv a) := isFlatProd_fibProd v hv _

private theorem powStep_w₂ (a : ℕ) :
    (powStep v hv a).w₂ = (powN v hv).map (0 : Fin (a + 2)).succAbove :=
  (Nerve.ofFibProd_map_succ v (fibProd v hv) a).symm

private theorem powN_gen (a : ℕ) (x : Bar p (rg ((powN v hv).obj (a + 1)))) :
    x ∈ AddSubgroup.closure
      {y | ∃ c s, y = (mor ((powN v hv).map (0 : Fin (a + 2)).succAbove)).bar c *
        (mor ((powN v hv).π (a + 1) 0)).bar s} := by
  have h := (powStep_flat v hv a).gen x
  rw [powStep_w₂ v hv a] at h
  exact h

private theorem powN_desc (a : ℕ) (M : AddSubgroup (Bar p (rg ((powN v hv).obj a))))
    (hM : ∀ r, ∀ w ∈ M, (mor (powBase v hv a)).bar r * w ∈ M) (x)
    (hx : (mor ((powN v hv).map (0 : Fin (a + 2)).succAbove)).bar x ∈ AddSubgroup.closure
      {y | ∃ w ∈ M, ∃ s, y = (mor ((powN v hv).map (0 : Fin (a + 2)).succAbove)).bar w *
        (mor ((powN v hv).π (a + 1) 0)).bar s}) : x ∈ M := by
  have h := (powStep_flat v hv a).desc M hM x
  rw [powStep_w₂ v hv a] at h
  exact h hx

/-- The Čech complex of a cover is exact modulo `p` in positive degrees. -/
private theorem exists_dBar (a : ℕ) (x : Bar p (rg ((powN v hv).obj (a + 1))))
    (hx : dBar (powN v hv) (a + 1) x = 0) : ∃ y, dBar (powN v hv) a y = x := by
  let N := powN v hv
  refine powN_desc v hv (a + 1) (dBar N a).range (fun r w hw => ?_) x ?_
  · obtain ⟨y, rfl⟩ := hw
    refine ⟨(mor (powBase v hv a)).bar r * y, ?_⟩
    rw [dBar_apply, dBar_apply, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← bar_mor_comp, map_powBase, mul_smul_comm]
  · have h1 : (mor (N.map (0 : Fin (a + 1 + 2)).succAbove)).bar x =
        ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • (mor (N.map j.succ.succAbove)).bar x := by
      rw [dBar_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul] at hx
      rw [← sub_eq_zero, sub_eq_add_neg, ← hx, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [h1]
    clear h1 hx
    have hgen := powN_gen v hv a x
    induction hgen using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, s, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨dBar N a c, ⟨c, rfl⟩, s, ?_⟩
      rw [dBar_apply, map_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_zsmul, smul_mul_assoc]
      congr 2
      · rw [← bar_mor_comp, ← bar_mor_comp, N.map_map, N.map_map]
        congr 4
        funext k
        change j.succ.succAbove (Fin.succAbove 0 k) = Fin.succAbove 0 (j.succAbove k)
        rw [Fin.zero_succAbove, Fin.zero_succAbove, Fin.succ_succAbove_succ]
      · rw [← bar_mor_comp, N.map_π, Fin.succ_succAbove_zero]
    | zero =>
      simp only [map_zero, smul_zero, sum_const_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      simp only [map_add, smul_add, sum_add_distrib]
      exact add_mem hy hz
    | neg y _ hy =>
      simp only [map_neg, smul_neg, sum_neg_distrib]
      exact neg_mem hy

/-- Modulo `p`, a degree-zero Čech cocycle for a cover comes from the base. -/
private theorem exists_base (x : Bar p (rg ((powN v hv).obj 0))) (hx : dBar (powN v hv) 0 x = 0) :
    ∃ y, (mor (powBase v hv 0)).bar y = x := by
  let N := powN v hv
  refine powN_desc v hv 0 (mor (powBase v hv 0)).bar.toAddMonoidHom.range
    (fun r w hw => ?_) x ?_
  · obtain ⟨y, rfl⟩ := hw
    exact ⟨r * y, map_mul (mor (powBase v hv 0)).bar r y⟩
  · have h4 (y : Bar p (rg V)) : (mor (N.π 0 0)).bar y = y := by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rfl
    refine AddSubgroup.subset_closure ⟨1, ⟨1, map_one (mor (powBase v hv 0)).bar⟩, x, ?_⟩
    rw [dBar_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hx
    rw [map_one, one_mul]
    refine hx.trans ?_
    have h1 : N.map (1 : Fin 2).succAbove ≫ N.π 0 0 = N.π 1 0 := N.map_π (1 : Fin 2).succAbove 0
    have h2 := bar_mor_comp (N.map (1 : Fin 2).succAbove) (N.π 0 0) x
    rw [h1] at h2
    exact (h2.trans (congrArg (mor (N.map (1 : Fin 2).succAbove)).bar (h4 x))).symm

end Cover

private theorem exists_dRing {V U : Obj p X} (v : V ⟶ U) (hv : Cov v) (a : ℕ)
    (x : rg ((powN v hv).obj (a + 1))) (hx : dRing (powN v hv) (a + 1) x = 0) :
    ∃ y, dRing (powN v hv) a y = x := by
  refine exists_of_exact_mod (dRing (powN v hv) a) (dRing (powN v hv) (a + 1)) (dRing_dRing _ a)
    (fun x hx => ?_) x hx
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at hx
  obtain ⟨y, hy⟩ := exists_dBar v hv a ((rg _).red x) ((dBar_red _ _ x).trans hx)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y, (bar_eq _ _).mp (hy.symm.trans (dBar_red _ a y))⟩

private theorem exists_base_ring {V U : Obj p X} (v : V ⟶ U) (hv : Cov v)
    (x : rg ((powN v hv).obj 0)) (hx : dRing (powN v hv) 0 x = 0) :
    ∃ y, mor (powBase v hv 0) y = x := by
  refine exists_of_exact_mod (mor (powBase v hv 0)).toAlg.toRingHom.toAddMonoidHom
    (dRing (powN v hv) 0) (fun y => ?_) (fun x hx => ?_) x hx
  · change dRing (powN v hv) 0 (mor (powBase v hv 0) y) = 0
    rw [dRing_apply, Fin.sum_univ_two, ← mor_comp, ← mor_comp, map_powBase, map_powBase]
    simp
  · rw [← Ideal.Quotient.eq_zero_iff_dvd] at hx
    obtain ⟨y, hy⟩ := exists_base v hv ((rg _).red x) ((dBar_red _ _ x).trans hx)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, (bar_eq _ _).mp hy.symm⟩

/-- **Descent.** The Čech complexes of the structure presheaf for covers are exact in positive
degrees. -/
private theorem good_structurePresheaf {V U : Obj p X} (v : V ⟶ U) (hv : (coverData p X).Cov v) :
    ((coverData p X).nerve v hv).Good (structurePresheaf p X) := by
  intro a x hx
  obtain ⟨x, rfl⟩ := (sec _).surjective x
  obtain ⟨y, rfl⟩ := exists_dRing v hv a x
    ((sec _).injective ((cd_sec _ _ x).symm.trans (hx.trans (map_zero (sec _)).symm)))
  exact ⟨sec _ y, cd_sec _ a y⟩

/-- For a scheme over `F_p`, the structure presheaf on the crystalline prismatic site is a sheaf.
-/
private theorem isSheaf_structurePresheaf :
    Presheaf.IsSheaf (topology p X) (structurePresheaf p X) := by
  refine isSheaf_of_cov (coverData p X) _ (fun {V U} v hv x hx => ?_) fun {V U} v hv x hx => ?_
  · obtain ⟨x, rfl⟩ := (sec _).surjective x
    have h1 : mor v x = 0 := (sec V).injective (hx.trans (map_zero (sec V)).symm)
    have h2 : Cov v := hv
    rw [(mor v).injective_of_bar h2.injective (h1.trans (map_zero (mor v)).symm), map_zero]
  · obtain ⟨x, rfl⟩ := (sec _).surjective x
    obtain ⟨y, rfl⟩ := exists_base_ring v hv x
      ((sec _).injective ((cd_sec _ _ x).symm.trans (hx.trans (map_zero (sec _)).symm)))
    refine ⟨sec _ y, ?_⟩
    have h1 : (coverData p X).toBase v hv = powBase v hv 0 := π_powBase v hv 0 0
    rw [h1]
    exact map_sec _ y

end SiteRings

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Products of complete rings with a Frobenius lift

Products of `FrobRing`s (`FrobRing.pi`), decompositions along finite complete families of orthogonal
idempotents fixed by Frobenius (`FrobRing.exists_decomposition`), and maps from the spectrum of a
finite product of rings (`SiteRings.exists_pull_pi`, `SiteRings.pull_pi_ext`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.CrystallineComparison.Internal

namespace FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

section Pi

variable {J : Type} (A : J → FrobRing p)

/-- Products. -/
private def pi : FrobRing p where
  carrier := ∀ i, A i
  φ :=
    { toFun := fun x i => (A i).φ (x i)
      map_one' := funext fun i => map_one _
      map_mul' := fun x y => funext fun i => map_mul _ _ _
      map_zero' := funext fun i => map_zero _
      map_add' := fun x y => funext fun i => map_add _ _ _
      commutes' := fun r => funext fun i => (A i).φ.commutes r }
  φ_sub_pow x := by
    choose y hy using fun i => (A i).φ_sub_pow (x i)
    exact ⟨y, funext hy⟩
  torsionFree x hx := funext fun i => (A i).torsionFree _ (congrFun hx i)
  complete := by
    refine isAdicComplete_of (fun x hx => funext fun i => (A i).eq_zero_of_dvd fun n => ?_)
      fun f hf => ?_
    · obtain ⟨y, hy⟩ := hx n
      exact ⟨y i, by rw [hy]; rfl⟩
    · choose g hg using hf
      choose x hx using fun i => (A i).exists_limit (fun n => f n i) fun n =>
        ⟨g n i, congrFun (hg n) i⟩
      refine ⟨x, fun n => ?_⟩
      choose y hy using fun i => hx i n
      exact ⟨y, funext hy⟩

/-- Projections. -/
private def piEval (i : J) : Hom (pi A) (A i) := ⟨Pi.evalAlgHom _ _ i, fun _ => rfl⟩

variable {A}

/-- Maps to a product. -/
private def piLift {T : FrobRing p} (G : ∀ i, Hom T (A i)) : Hom T (pi A) :=
  ⟨AlgHom.pi fun i => (G i).toAlg, fun x => funext fun i => (G i).comm x⟩

/-- The reduction of a product. -/
private theorem piEval_bar_bijective :
    Function.Bijective fun (x : Bar p (pi A)) (i : J) => (piEval A i).bar x := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [bar_eq]
    choose z hz using fun i => (bar_eq _ _).mp (congrFun h i)
    exact ⟨z, funext hz⟩
  · intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨(pi A).red x, funext hx⟩

end Pi

section Corner

variable (B : FrobRing p) (e : B) (he : e * e = e) (hφ : B.φ e = e)

include he hφ in
/-- **Corners.** For a Frobenius-fixed idempotent `e`, there is a quotient of `B` in which `e`
becomes `1` and whose kernel is annihilated by `e`. -/
private theorem exists_corner :
    ∃ (B' : FrobRing p) (π : Hom B B'), Function.Surjective π ∧ π e = 1 ∧
      ∀ x, π x = 0 → e * x = 0 := by
  let I : Ideal B := Ideal.span {1 - e}
  have hI (x : B) : x ∈ I ↔ e * x = 0 := by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
    · intro h
      exact ⟨x, by rw [sub_mul, one_mul, h, sub_zero]⟩
  have hφI : I ≤ I.comap B.φ.toRingHom := fun x hx => by
    rw [hI] at hx
    change B.φ x ∈ I
    rw [hI]
    have h := congrArg B.φ hx
    rwa [map_mul, hφ, map_zero] at h
  have hmk (x y : B) : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ e * x = e * y := by
    rw [Ideal.Quotient.eq, hI, mul_sub, sub_eq_zero]
  have hdvd (n : ℕ) (x : B) : (p : B ⧸ I) ^ n ∣ Ideal.Quotient.mk I x ↔ (p : B) ^ n ∣ e * x := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, ← map_mul, hmk] at hy
      exact ⟨e * y, by rw [hy]; ring⟩
    · rintro ⟨y, hy⟩
      refine ⟨Ideal.Quotient.mk I y, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, ← map_mul, hmk, ← hy, ← mul_assoc, he]
  let B' : FrobRing p :=
    { carrier := B ⧸ I
      φ := { Ideal.quotientMap I B.φ.toRingHom hφI with
        commutes' := fun r => congrArg (Ideal.Quotient.mk I) (B.φ.commutes r) }
      φ_sub_pow := fun x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h := map_dvd (Ideal.Quotient.mk I) (B.φ_sub_pow x)
        rwa [map_natCast, map_sub, map_pow] at h
      torsionFree := fun x hx => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, ← map_zero (Ideal.Quotient.mk I),
          hmk, mul_zero] at hx
        rw [← map_zero (Ideal.Quotient.mk I), hmk, mul_zero]
        exact B.torsionFree _ (by rw [← hx]; ring)
      complete := by
        refine isAdicComplete_of (fun x hx => ?_) fun f hf => ?_
        · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [← map_zero (Ideal.Quotient.mk I), hmk, mul_zero]
          exact B.eq_zero_of_dvd fun n => (hdvd n x).mp (hx n)
        · choose g hg using fun n => Ideal.Quotient.mk_surjective (f n)
          obtain ⟨x, hx⟩ := B.exists_limit (fun n => e * g n) fun n => by
            have h := hf n
            rw [← hg, ← hg, ← map_sub, hdvd] at h
            rwa [← mul_sub]
          refine ⟨Ideal.Quotient.mk I x, fun n => ?_⟩
          rw [← hg, ← map_sub, hdvd]
          have h : e * (g n - x) = e * (e * g n - x) := by
            rw [mul_sub, mul_sub, ← mul_assoc, he]
          rw [h]
          exact dvd_mul_of_dvd_right (hx n) _ }
  refine ⟨B', ⟨Ideal.Quotient.mkₐ ℤ_[p] I, fun _ => rfl⟩, Ideal.Quotient.mk_surjective, ?_,
    fun x hx => ?_⟩
  · exact (hmk e 1).mpr (by rw [he, mul_one])
  · exact (hI x).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

end Corner

/-- **Decomposition of a `FrobRing` along a finite complete orthogonal family of Frobenius-fixed
idempotents.** -/
private theorem exists_decomposition {J : Type} [Fintype J] (B : FrobRing p) (e : J → B)
    (he : CompleteOrthogonalIdempotents e) (hφ : ∀ i, B.φ (e i) = e i) :
    ∃ (B' : J → FrobRing p) (π : ∀ i, Hom B (B' i)), (∀ i, π i (e i) = 1) ∧
      Function.Bijective (piLift π) := by
  choose B' π hs h1 h0 using fun i => exists_corner B (e i) (he.idem i) (hφ i)
  refine ⟨B', π, h1, ?_, fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h (i : J) : e i * x = 0 := h0 i x (congrFun hx i)
    rw [← one_mul x, ← he.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => h i
  · choose x hx using fun i => hs i (y i)
    refine ⟨∑ i, e i * x i, funext fun i => ?_⟩
    change π i (∑ k, e k * x k) = y i
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => ?_, map_mul, h1,
      one_mul, hx]
    have h2 : π i (e k) = 0 := by
      have h3 := congrArg (π i) (he.ortho hk)
      rwa [map_mul, h1, mul_one, map_zero] at h3
    rw [map_mul, h2, zero_mul]

/-- Maps into a decomposed ring. -/
private theorem exists_hom_of_bijective {J : Type} {B T : FrobRing p} {B' : J → FrobRing p}
    {π : ∀ i, Hom B (B' i)} (hπ : Function.Bijective (piLift π)) (G : ∀ i, Hom T (B' i)) :
    ∃ F : Hom T B, ∀ i x, π i (F x) = G i x := by
  let ε : B ≃+* pi B' := RingEquiv.ofBijective (piLift π).toAlg.toRingHom hπ
  have hε (x : pi B') (i : J) : π i (ε.symm x) = x i := congrFun (ε.apply_symm_apply x) i
  refine ⟨Hom.ofRingHom (ε.symm.toRingHom.comp (piLift G).toAlg.toRingHom) fun x => hπ.1 ?_,
    fun i x => hε _ i⟩
  funext i
  change π i (B.φ (ε.symm (piLift G x))) = π i (ε.symm (piLift G (T.φ x)))
  rw [← Hom.φ_apply, hε, hε]
  exact (G i).φ_apply x

/-- The reduction of a decomposed ring. -/
private theorem bar_bijective_of_bijective {J : Type} {B : FrobRing p} {B' : J → FrobRing p}
    {π : ∀ i, Hom B (B' i)} (hπ : Function.Bijective (piLift π)) :
    Function.Bijective fun (x : Bar p B) (i : J) => (π i).bar x := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [bar_eq]
    choose z hz using fun i => (bar_eq _ _).mp (congrFun h i)
    obtain ⟨w, hw⟩ := hπ.2 z
    refine ⟨w, hπ.1 (funext fun i => ?_)⟩
    change π i (x - y) = π i (p * w)
    rw [map_sub, map_mul, map_natCast]
    have h1 : π i w = z i := congrFun hw i
    rw [h1]
    exact hz i
  · intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    obtain ⟨w, hw⟩ := hπ.2 x
    refine ⟨B.red w, funext fun i => ?_⟩
    change (B' i).red (π i w) = y i
    have h1 : π i w = x i := congrFun hw i
    rw [h1]
    exact hx i

end FrobRing

namespace SiteRings

section Pull

variable {J : Type} [Finite J] {R : Type} [CommRing R] {R' : J → Type} [∀ i, CommRing (R' i)]
  (ρ : ∀ i, R →+* R' i) (hρ : Function.Bijective fun x i => ρ i x) {W : Scheme.{0}}

include hρ

/-- **Gluing over a finite product.** -/
private theorem exists_pull_pi (h : ∀ i, Spec (CommRingCat.of (R' i)) ⟶ W) :
    ∃ g : Spec (CommRingCat.of R) ⟶ W, ∀ i, pull (ρ i) g = h i := by
  let ε : R ≃+* (∀ i, R' i) := RingEquiv.ofBijective (RingHom.pi ρ) hρ
  let σ := sigmaSpec fun i => CommRingCat.of (R' i)
  have hσ : IsIso σ := inferInstance
  let g₀ : Spec (CommRingCat.of (∀ i, R' i)) ⟶ W := inv σ ≫ Sigma.desc h
  refine ⟨pull ε.symm.toRingHom g₀, fun i => ?_⟩
  have h1 : (ρ i).comp ε.symm.toRingHom = Pi.evalRingHom R' i := RingHom.ext fun x =>
    congrFun (ε.apply_symm_apply x) i
  rw [pull_pull, h1]
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom R' i)) ≫ inv σ ≫ Sigma.desc h = h i
  have h2 : Sigma.ι (fun i => Spec (CommRingCat.of (R' i))) i ≫ σ =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom R' i)) := ι_sigmaSpec _ i
  rw [← h2, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

/-- Uniqueness of gluing over a finite product. -/
private theorem pull_pi_ext {g g' : Spec (CommRingCat.of R) ⟶ W}
    (h : ∀ i, pull (ρ i) g = pull (ρ i) g') : g = g' := by
  let ε : R ≃+* (∀ i, R' i) := RingEquiv.ofBijective (RingHom.pi ρ) hρ
  let σ := sigmaSpec fun i => CommRingCat.of (R' i)
  have hσ : IsIso σ := inferInstance
  have key (g : Spec (CommRingCat.of R) ⟶ W) (i : J) :
      Sigma.ι (fun i => Spec (CommRingCat.of (R' i))) i ≫ σ ≫ pull ε.toRingHom g =
        pull (ρ i) g := by
    have h2 : Sigma.ι (fun i => Spec (CommRingCat.of (R' i))) i ≫ σ =
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom R' i)) := ι_sigmaSpec _ i
    rw [← Category.assoc, h2]
    exact pull_pull (Pi.evalRingHom R' i) ε.toRingHom g
  have h1 : σ ≫ pull ε.toRingHom g = σ ≫ pull ε.toRingHom g' :=
    Sigma.hom_ext _ _ fun i => by rw [key, key, h]
  rw [cancel_epi] at h1
  rw [(pull_equiv ε g _).mp rfl, h1, ← (pull_equiv ε g' _).mp rfl]

end Pull

end SiteRings

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The covering object of the crystalline prismatic site

Let `p` be prime and `X` a scheme over `F_p`. A `FrameCover p X I S` consists of a system of reduced
framed rings indexed by nonempty finite tuples in `I`, with finite coordinate index `S` with
decidable equality, and compatible maps of their spectra to `X` satisfying the intersection and
covering conditions. If `I` is finite, the product of the universal framed-point rings over all
tuples of length `a + 1` defines an object `Q a` of the crystalline prismatic site (`FrameCover.Q`).
It is the `(a + 1)`-fold power of `Q 0` (`FrameCover.nerve`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Finset
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing SiteRings

/-- A `FrameSystem` of reduced framed rings with finite coordinate index `S` with decidable
equality, equipped with compatible maps of spectra to `X` satisfying the intersection and covering
conditions. -/
structure FrameCover (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) (I S : Type)
    [Fintype S] [DecidableEq S] extends FrameSystem p I S where
  /-- The maps to `X`. -/
  u : ∀ {a : ℕ} (i : Fin (a + 1) → I), Spec (CommRingCat.of (R i)) ⟶ X.left
  /-- The maps of spectra to `X` are compatible with reindexing of tuples. -/
  u_r : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I),
    pull (r θ i) (u (i ∘ θ)) = u i
  /-- Two ring maps out of a tuple ring are equal if they give the same affine point of `X`. -/
  u_inj : ∀ {a : ℕ} (i : Fin (a + 1) → I) {B : Type} [CommRing B] (g g' : R i →+* B),
    pull g (u i) = pull g' (u i) → g = g'
  /-- An affine point that lifts to each individual chart of a tuple lifts to the tuple chart. -/
  u_lift : ∀ {a : ℕ} (i : Fin (a + 1) → I) {B : Type} [CommRing B]
    (f : Spec (CommRingCat.of B) ⟶ X.left),
    (∀ j, ∃ g : R (i ∘ fun _ : Fin (0 + 1) => j) →+* B, pull g (u _) = f) →
      ∃ g : R i →+* B, pull g (u i) = f
  /-- Every affine point of `X` lifts to individual charts after restricting to a finite family of
  principal opens whose defining elements generate the unit ideal. -/
  u_cover : ∀ {B : Type} [CommRing B] (f : Spec (CommRingCat.of B) ⟶ X.left),
    ∃ (n : ℕ) (b : Fin n → B), Ideal.span (Set.range b) = ⊤ ∧
      ∀ j, ∃ (i : Fin (0 + 1) → I) (g : R i →+* Localization.Away (b j)),
        pull g (u i) = pull (algebraMap B (Localization.Away (b j))) f

namespace FrameCover

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p} {I S : Type} [Fintype S]
  [DecidableEq S] (E : FrameCover p X I S)

/-- The product of the rings of the universal framed points for the tuples of a given length. -/
private abbrev AQ (a : ℕ) : FrobRing p := FrobRing.pi fun i : Fin (a + 1) → I => E.A i

private theorem hom_comp_bar {A B C : FrobRing p} (F : FrobRing.Hom B C) (G : FrobRing.Hom A B) :
    F.bar.comp G.bar = (F.comp G).bar := RingHom.ext fun x => (Hom.bar_comp F G x).symm

private theorem pull_comp_bar {A B C : FrobRing p} (F : FrobRing.Hom B C) (G : FrobRing.Hom A B)
    {W : Scheme.{0}} (g : Spec (CommRingCat.of (Bar p A)) ⟶ W) :
    pull (F.comp G).bar g = pull F.bar (pull G.bar g) := by rw [pull_pull, hom_comp_bar]

/-- A morphism from a product of `FrobRing`s sending the idempotent of a factor to `1` factors
through that projection. -/
private theorem exists_factor {J : Type} [DecidableEq J] {A : J → FrobRing p} {T : FrobRing p}
    (H : FrobRing.Hom (FrobRing.pi A) T) (k : J) (h : H (Pi.single k 1 : ∀ i, A i) = 1) :
    ∃ G : FrobRing.Hom (A k) T, ∀ x : FrobRing.pi A, H x = G (x k) := by
  let ι : A k → FrobRing.pi A := fun y => (Pi.single k y : ∀ i, A i)
  have hιmul (x y : A k) : ι (x * y) = ι x * ι y := by
    funext i
    change (Pi.single k (x * y) : ∀ i, A i) i =
      (Pi.single k x : ∀ i, A i) i * (Pi.single k y : ∀ i, A i) i
    by_cases hi : i = k
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_mul]
  have hιadd (x y : A k) : ι (x + y) = ι x + ι y := by
    funext i
    change (Pi.single k (x + y) : ∀ i, A i) i =
      (Pi.single k x : ∀ i, A i) i + (Pi.single k y : ∀ i, A i) i
    by_cases hi : i = k
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, add_zero]
  have hι0 : ι 0 = 0 := Pi.single_zero k
  have hιφ (x : A k) : (FrobRing.pi A).φ (ι x) = ι ((A k).φ x) := by
    funext i
    change (A i).φ ((Pi.single k x : ∀ i, A i) i) = (Pi.single k ((A k).φ x) : ∀ i, A i) i
    by_cases hi : i = k
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  let G₀ : A k →+* T :=
    { toFun := fun y => H (ι y)
      map_one' := h
      map_mul' := fun x y => by rw [hιmul, map_mul]
      map_zero' := by rw [hι0, map_zero]
      map_add' := fun x y => by rw [hιadd, map_add] }
  refine ⟨Hom.ofRingHom G₀ fun x => ?_, fun x => ?_⟩
  · change T.φ (H (ι x)) = H (ι ((A k).φ x))
    rw [Hom.φ_apply, hιφ]
  · change H x = H (ι (x k))
    have h1 : ι (x k) = ι 1 * x := by
      funext i
      change (Pi.single k (x k) : ∀ i, A i) i = (Pi.single k 1 : ∀ i, A i) i * x i
      by_cases hi : i = k
      · subst hi
        rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_mul]
    have h2 : H (ι 1) = 1 := h
    rw [h1, map_mul, h2, one_mul]

section Transition

variable {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1))

/-- The transition maps of the products. -/
private def QR : FrobRing.Hom (E.AQ b) (E.AQ a) :=
  piLift fun i => (E.tr θ i).comp (piEval _ (i ∘ θ))

private theorem QR_apply (x : E.AQ b) (i : Fin (a + 1) → I) :
    E.QR θ x i = E.tr θ i (x (i ∘ θ)) := rfl

private theorem piEval_comp_QR (i : Fin (a + 1) → I) :
    (piEval _ i).comp (E.QR θ) = (E.tr θ i).comp (piEval _ (i ∘ θ)) := rfl

end Transition

variable [Finite I]

private theorem exists_gQ (a : ℕ) : ∃ g : Spec (CommRingCat.of (Bar p (E.AQ a))) ⟶ X.left,
    ∀ i : Fin (a + 1) → I, pull (piEval _ i).bar g = pull (E.q i).g (E.u i) :=
  exists_pull_pi _ piEval_bar_bijective _

/-- The point of the product. -/
private def gQ (a : ℕ) : Spec (CommRingCat.of (Bar p (E.AQ a))) ⟶ X.left := (E.exists_gQ a).choose

private theorem pull_gQ {a : ℕ} (i : Fin (a + 1) → I) :
    pull (piEval _ i).bar (E.gQ a) = pull (E.q i).g (E.u i) := (E.exists_gQ a).choose_spec i

/-- **The covering object and its powers for a frame cover with finite cover index.** -/
private def Q (a : ℕ) : Obj p X := SiteRings.mk (E.AQ a) (E.gQ a)

/-- The point of the product, restricted along a map which factors through a projection. -/
private theorem pull_of_factor {a : ℕ} (i : Fin (a + 1) → I) {T : FrobRing p}
    (G : FrobRing.Hom (E.A i) T) :
    pull (G.comp (piEval _ i)).bar (E.gQ a) = pull (G.bar.comp (E.q i).g) (E.u i) := by
  rw [pull_comp_bar, pull_gQ, pull_pull]

private theorem pull_QR {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) :
    pull (E.QR θ).bar (E.gQ b) = E.gQ a := by
  refine pull_pi_ext _ piEval_bar_bijective fun i => ?_
  rw [← pull_comp_bar, piEval_comp_QR, pull_of_factor, pull_gQ, ← E.u_r θ i, pull_pull]
  congr 1
  exact RingHom.ext fun x => E.tr_g θ i x

private theorem pull_toMk_QR {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) :
    pull ((toMk (E.AQ a) (E.gQ a)).comp (E.QR θ)).bar (E.gQ b) =
      pt (SiteRings.mk (E.AQ a) (E.gQ a)) := by rw [pull_comp_bar, pull_QR, pt_mk]

/-- The transition maps. -/
private def Qmap {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) : E.Q a ⟶ E.Q b :=
  toMkHom _ _ ((toMk _ _).comp (E.QR θ)) (E.pull_toMk_QR θ)

/-- The ring map underlying a map to `Q a`. -/
private def ringOf {a : ℕ} {P : Obj p X} (f : P ⟶ E.Q a) : FrobRing.Hom (E.AQ a) (rg P) :=
  (mor f).comp (toMk _ _)

private theorem pull_ringOf {a : ℕ} {P : Obj p X} (f : P ⟶ E.Q a) :
    pull (E.ringOf f).bar (E.gQ a) = pt P := pull_mor_mk _ _ f

private theorem ringOf_injective {a : ℕ} {P : Obj p X} {f f' : P ⟶ E.Q a}
    (h : ∀ x, E.ringOf f x = E.ringOf f' x) : f = f' := mk_hom_ext _ _ h

/-! ### The covering object -/

/-- In a commutative ring, given finitely many complete orthogonal families of idempotents indexed
by the same finite set, the products obtained by choosing one idempotent from each family form a
complete orthogonal family. -/
private theorem prod_idem {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] {B : Type}
    [CommRing B] (e : J → K → B) (he : ∀ j, CompleteOrthogonalIdempotents (e j)) :
    CompleteOrthogonalIdempotents fun i : J → K => ∏ j, e j (i j) := by
  classical
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro i i' hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [← prod_mul_distrib]
    exact prod_eq_zero (mem_univ j) ((he j).ortho hj)
  · have h := prod_univ_sum (fun _ : J => (univ : Finset K)) e
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact prod_eq_one fun j _ => (he j).complete

private theorem idem_mul_prod {J B : Type} [Fintype J] [CommRing B] (x : J → B)
    (hx : ∀ j, x j * x j = x j) (j : J) : x j * ∏ k, x k = ∏ k, x k := by
  classical
  rw [← mul_prod_erase univ x (mem_univ j), ← mul_assoc, hx]

/-- A tuple of length one with the given entry. -/
private abbrev one (k : I) : Fin (0 + 1) → I := fun _ => k

omit [Finite I] in
private theorem AQ_φ_single {a : ℕ} [DecidableEq I] (k : Fin (a + 1) → I) :
    (E.AQ a).φ (Pi.single k 1 : ∀ i : Fin (a + 1) → I, E.A i) =
      (Pi.single k 1 : ∀ i : Fin (a + 1) → I, E.A i) := by
  funext i
  change (E.A i).φ ((Pi.single k 1 : ∀ i : Fin (a + 1) → I, E.A i) i) = _
  by_cases hi : i = k
  · subst hi
    rw [Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne hi, map_zero]

omit [Finite I] in
/-- A map from the product `E.AQ a` for finite `I` sends the single-factor idempotents to a complete
orthogonal family. -/
private theorem complete_single {T : FrobRing p} [Fintype I] [DecidableEq I] {a : ℕ}
    (H : FrobRing.Hom (E.AQ a) T) : CompleteOrthogonalIdempotents fun k : Fin (a + 1) → I =>
      H (Pi.single k 1 : ∀ i : Fin (a + 1) → I, E.A i) := by
  have h := CompleteOrthogonalIdempotents.single fun i : Fin (a + 1) → I => (E.A i : Type)
  exact h.map H.toAlg.toRingHom

omit [Finite I] in
private theorem complete_single_one {T : FrobRing p} [Fintype I] [DecidableEq I]
    (H : FrobRing.Hom (E.AQ 0) T) : CompleteOrthogonalIdempotents fun k : I =>
      H (Pi.single (one k) 1 : ∀ i : Fin (0 + 1) → I, E.A i) := by
  have h := E.complete_single H
  let ε : I ≃ (Fin (0 + 1) → I) := (Equiv.funUnique (Fin 1) I).symm
  exact (CompleteOrthogonalIdempotents.equiv ε).mpr h

private theorem exists_lift {a : ℕ} {P : Obj p X} (f : Fin (a + 1) → (P ⟶ E.Q 0)) :
    ∃ g : P ⟶ E.Q a, ∀ j, g ≫ E.Qmap (fun _ => j) = f j := by
  classical
  have := Fintype.ofFinite I
  let F (j : Fin (a + 1)) : FrobRing.Hom (E.AQ 0) (rg P) := E.ringOf (f j)
  let e (j : Fin (a + 1)) (k : I) : rg P :=
    F j (Pi.single (one k) 1 : ∀ i : Fin (0 + 1) → I, E.A i)
  have he (j) : CompleteOrthogonalIdempotents (e j) := E.complete_single_one (F j)
  have heφ (j) (k) : (rg P).φ (e j k) = e j k := by
    exact ((F j).φ_apply _).trans (congrArg (F j) (E.AQ_φ_single (one k)))
  obtain ⟨B', π, hπ1, hπ⟩ := exists_decomposition (rg P) _ (prod_idem e he) fun i => by
    rw [map_prod]
    exact prod_congr rfl fun j _ => heφ j _
  have hπe (i : Fin (a + 1) → I) (j) : π i (e j (i j)) = 1 := by
    have h1 := congrArg (π i) (idem_mul_prod (fun j => e j (i j)) (fun j => (he j).idem _) j)
    rwa [map_mul, hπ1, mul_one] at h1
  choose G hG using fun (i : Fin (a + 1) → I) (j : Fin (a + 1)) =>
    exists_factor ((π i).comp (F j)) (i ∘ fun _ : Fin (0 + 1) => j) (hπe i j)
  have hGπ (i j) : (G i j).comp (piEval _ (i ∘ fun _ : Fin (0 + 1) => j)) = (π i).comp (F j) :=
    DFunLike.ext _ _ fun x => (hG i j x).symm
  -- the points on the pieces
  have hpt (i j) : pull ((G i j).bar.comp (E.q (i ∘ fun _ : Fin (0 + 1) => j)).g) (E.u _) =
      pull (π i).bar (pt P) := by
    rw [← E.pull_of_factor, hGπ, pull_comp_bar, pull_ringOf]
  choose g hg using fun i => E.u_lift i (pull (π i).bar (pt P)) fun j => ⟨_, hpt i j⟩
  have hgr (i j) (x) : g i (E.r (fun _ : Fin (0 + 1) => j) i x) =
      (G i j).bar ((E.q (i ∘ fun _ : Fin (0 + 1) => j)).g x) := by
    refine RingHom.congr_fun (E.u_inj _ ((g i).comp (E.r (fun _ : Fin (0 + 1) => j) i))
      ((G i j).bar.comp (E.q _).g) ?_) x
    rw [← pull_pull, E.u_r, hg, hpt]
  let pts (i : Fin (a + 1) → I) : Pt (E.z i) (B' i) :=
    { g := g i
      b := fun s => G i s.2 ((E.q (i ∘ fun _ : Fin (0 + 1) => s.2)).b (s.1, 0))
      φ_b := fun s => by rw [Hom.φ_apply, (E.q _).φ_b, map_pow]
      g_z := fun s => by
        have h1 : E.z i s = E.r (fun _ : Fin (0 + 1) => s.2) i (E.z _ (s.1, 0)) :=
          (E.r_z (fun _ : Fin (0 + 1) => s.2) i (s.1, 0)).symm
        rw [h1, hgr, (E.q _).g_z, map_pow]
        rfl }
  let K (i : Fin (a + 1) → I) : FrobRing.Hom (E.A i) (B' i) := (E.hq i).lift (pts i)
  have hKg (i) (x) : (K i).bar ((E.q i).g x) = g i x := (E.hq i).lift_g (pts i) x
  have hKb (i) (s) : K i ((E.q i).b s) = G i s.2 ((E.q _).b (s.1, 0)) := (E.hq i).lift_b (pts i) s
  have hKtr (i j) : (K i).comp (E.tr (fun _ : Fin (0 + 1) => j) i) = G i j := by
    refine (E.hq _).hom_ext (fun x => ?_) fun s => ?_
    · rw [Hom.bar_comp, E.tr_g, hKg, hgr]
    · rw [Hom.comp_apply, E.tr_b, hKb]
      have h1 : (s.1, (0 : Fin (0 + 1))) = s := Prod.ext rfl (Fin.ext (by omega))
      exact congrArg (fun s => G i j ((E.q _).b s)) h1
  obtain ⟨L, hL⟩ := exists_hom_of_bijective hπ fun i => (K i).comp (piEval (fun i => E.A i) i)
  have hLπ (i) : (π i).comp L = (K i).comp (piEval (fun i => E.A i) i) := DFunLike.ext _ _ (hL i)
  have hLg : pull L.bar (E.gQ a) = pt P := by
    refine pull_pi_ext _ (bar_bijective_of_bijective hπ) fun i => ?_
    rw [← pull_comp_bar, hLπ, pull_of_factor, ← hg i]
    congr 1
    exact RingHom.ext (hKg i)
  refine ⟨toMkHom _ _ L hLg, fun j => E.ringOf_injective fun x => ?_⟩
  change L (E.QR (fun _ => j) x) = F j x
  refine hπ.1 (funext fun i => ?_)
  change π i (L (E.QR (fun _ => j) x)) = π i (F j x)
  rw [hL]
  refine Eq.trans ?_ (hG i j x).symm
  exact DFunLike.congr_fun (hKtr i j) _

omit [Finite I] in
/-- The idempotent of a factor as a product of idempotents from the first object. -/
private theorem prod_QR_single [DecidableEq I] {a : ℕ} (i : Fin (a + 1) → I) :
    ∏ j, E.QR (fun _ : Fin (0 + 1) => j) (Pi.single (one (i j)) 1 : ∀ i : Fin (0 + 1) → I, E.A i) =
      (Pi.single i 1 : ∀ i : Fin (a + 1) → I, E.A i) := by
  funext i'
  refine (Finset.prod_apply i' _ _).trans ?_
  have h (j : Fin (a + 1)) : (E.QR (fun _ : Fin (0 + 1) => j)
      (Pi.single (one (i j)) 1 : ∀ i : Fin (0 + 1) → I, E.A i)) i' =
        if i' j = i j then 1 else 0 := by
    change E.tr (fun _ : Fin (0 + 1) => j) i' ((Pi.single (one (i j)) 1 :
      ∀ i : Fin (0 + 1) → I, E.A i) (i' ∘ fun _ : Fin (0 + 1) => j)) = _
    have h2 (k : Fin (0 + 1) → I) : (Pi.single (one (i j)) 1 : ∀ i : Fin (0 + 1) → I, E.A i) k =
        if k 0 = i j then 1 else 0 := by
      by_cases hk : k = one (i j)
      · subst hk
        rw [Pi.single_eq_same, ite_eq_left rfl]
      · rw [Pi.single_eq_of_ne hk, ite_eq_right fun h1 => hk (funext fun l => by
          rw [Subsingleton.elim (α := Fin 1) l 0]
          exact h1)]
    rw [h2]
    change E.tr _ i' (if i' j = i j then 1 else 0) = _
    split_ifs
    · exact map_one _
    · exact map_zero _
  rw [prod_congr rfl fun j _ => h j]
  by_cases hi : i' = i
  · subst hi
    rw [Pi.single_eq_same]
    exact prod_eq_one fun j _ => ite_eq_left rfl
  · rw [Pi.single_eq_of_ne hi]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

private theorem Q_hom_ext {a : ℕ} {P : Obj p X} (f f' : P ⟶ E.Q a)
    (h : ∀ j, f ≫ E.Qmap (fun _ : Fin (0 + 1) => j) = f' ≫ E.Qmap fun _ : Fin (0 + 1) => j) :
    f = f' := by
  classical
  have := Fintype.ofFinite I
  let H := E.ringOf f
  let H' := E.ringOf f'
  have hH (j) (x : E.AQ 0) : H (E.QR (fun _ : Fin (0 + 1) => j) x) =
      H' (E.QR (fun _ : Fin (0 + 1) => j) x) := congrArg (fun q => E.ringOf q x) (h j)
  let e (i : Fin (a + 1) → I) : rg P := H (Pi.single i 1 : ∀ i : Fin (a + 1) → I, E.A i)
  have he' (i : Fin (a + 1) → I) : H' (Pi.single i 1 : ∀ i : Fin (a + 1) → I, E.A i) = e i := by
    change _ = H _
    rw [← prod_QR_single, map_prod, map_prod]
    exact prod_congr rfl fun j _ => (hH j _).symm
  obtain ⟨B', π, hπ1, hπ⟩ := exists_decomposition (rg P) e (E.complete_single H) fun i =>
    (H.φ_apply _).trans (congrArg H (E.AQ_φ_single i))
  choose G hG using fun i => exists_factor ((π i).comp H) i (hπ1 i)
  choose G' hG' using fun i => exists_factor ((π i).comp H') i
    ((congrArg (π i) (he' i)).trans (hπ1 i))
  have hGπ (i) : (G i).comp (piEval _ i) = (π i).comp H := DFunLike.ext _ _ fun x => (hG i x).symm
  have hGπ' (i) : (G' i).comp (piEval _ i) = (π i).comp H' :=
    DFunLike.ext _ _ fun x => (hG' i x).symm
  have hGG (i) : G i = G' i := by
    refine (E.hq i).hom_ext (fun x => ?_) fun s => ?_
    · refine RingHom.congr_fun (E.u_inj i ((G i).bar.comp (E.q i).g) ((G' i).bar.comp (E.q i).g)
        ?_) x
      rw [← pull_of_factor, ← pull_of_factor, hGπ, hGπ', pull_comp_bar, pull_comp_bar,
        pull_ringOf, pull_ringOf]
    · let y : E.AQ 0 := (Pi.single (i ∘ fun _ : Fin (0 + 1) => s.2) ((E.q _).b (s.1, 0)) :
        ∀ i : Fin (0 + 1) → I, E.A i)
      have h1 : (E.q i).b s = E.QR (fun _ : Fin (0 + 1) => s.2) y i := by
        have h2 : y (i ∘ fun _ : Fin (0 + 1) => s.2) = (E.q _).b (s.1, 0) := Pi.single_eq_same _ _
        rw [QR_apply, h2]
        exact (E.tr_b (fun _ : Fin (0 + 1) => s.2) i (s.1, 0)).symm
      rw [h1, ← hG, ← hG']
      exact congrArg (π i) (hH s.2 y)
  refine E.ringOf_injective fun x => hπ.1 (funext fun i => ?_)
  change π i (H x) = π i (H' x)
  exact (hG i x).trans ((congrArg (fun q => q (x i)) (hGG i)).trans (hG' i x).symm)

/-- **The nerve of the covering object for a frame cover with finite cover index.** -/
private def nerve : Nerve (E.Q 0) where
  B _ := Unit
  β _ := ()
  obj := E.Q
  π _ j := E.Qmap fun _ => j
  β_π _ _ _ _ := rfl
  lift _ f _ := (E.exists_lift f).choose
  lift_π _ f _ j := (E.exists_lift f).choose_spec j
  hom_ext _ f f' h := E.Q_hom_ext f f' h

private theorem nerve_map {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) : E.nerve.map θ = E.Qmap θ := by
  refine E.nerve.hom_ext _ _ _ fun j => (E.nerve.map_π θ j).trans ?_
  change E.Qmap (fun _ => θ j) = E.Qmap θ ≫ E.Qmap fun _ => j
  refine E.ringOf_injective fun x => ?_
  change E.QR (fun _ => θ j) x = E.QR θ (E.QR (fun _ => j) x)
  funext i
  exact (DFunLike.congr_fun (E.tr_comp θ (fun _ : Fin (0 + 1) => j) i) _).symm

end FrameCover

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Every object is covered by objects over the covering object

For prime `p`, one can adjoin rank-one `p`-th roots modulo `p` of finitely many elements of a
`FrobRing` by a morphism faithfully flat modulo `p`. These roots satisfy `φ(b) = b ^ p`
(`FrobRing.exists_roots`).
For a `FrameCover` with finite index set, every object of the crystalline prismatic site has a cover
which maps to its covering object (`FrameCover.exists_cover`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Finset
open MathlibExt.CrystallineComparison.Internal.RankOneRoot
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite

namespace MathlibExt.CrystallineComparison.Internal

section Flat

/-- Quotients of faithfully flat algebras. -/
private theorem faithfullyFlat_quotient {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (I : Ideal A) :
    (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B)
      Ideal.le_comap_map).FaithfullyFlat := by
  have h : Module.FaithfullyFlat (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Module.FaithfullyFlat.of_linearEquiv _ _
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  rw [← RingHom.faithfullyFlat_algebraMap_iff] at h
  have h1 : algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)) =
      Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  rwa [h1] at h

/-- A ring map to a finite product is faithfully flat if its components are flat and jointly
surjective on spectra. -/
private theorem faithfullyFlat_of_components {J : Type} [Finite J] {B C : Type} [CommRing B]
    [CommRing C] {C' : J → Type} [∀ j, CommRing (C' j)] (f : B →+* C) (ρ : ∀ j, C →+* C' j)
    (hρ : Function.Bijective fun x j => ρ j x) (h1 : ∀ j, ((ρ j).comp f).Flat)
    (h2 : ∀ q : PrimeSpectrum B, ∃ j, q ∈ Set.range (PrimeSpectrum.comap ((ρ j).comp f))) :
    f.FaithfullyFlat := by
  have := Fintype.ofFinite J
  classical
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  constructor
  · let ε : C ≃+* (∀ j, C' j) := RingEquiv.ofBijective (RingHom.pi ρ) hρ
    have h3 : (RingHom.pi fun j => (ρ j).comp f).Flat := by
      let _ : ∀ j, Algebra B (C' j) := fun j => ((ρ j).comp f).toAlgebra
      have h4 : ∀ j, Module.Flat B (C' j) := h1
      have h5 : Module.Flat B (∀ j, C' j) :=
        Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype B J C').symm
      exact h5
    have h4 : f = ε.symm.toRingHom.comp (RingHom.pi fun j => (ρ j).comp f) := by
      refine RingHom.ext fun x => ?_
      exact (ε.symm_apply_apply (f x)).symm
    rw [h4]
    exact h3.comp (RingHom.Flat.of_bijective ε.symm.bijective)
  · intro q
    obtain ⟨j, q', rfl⟩ := h2 q
    exact ⟨PrimeSpectrum.comap (ρ j) q', (PrimeSpectrum.comap_comp_apply _ _ _).symm⟩

end Flat

namespace FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The morphism `adjoinOf A y` adjoining a rank-one `p`-th root modulo `p` is faithfully flat
modulo `p`.** -/
private theorem faithfullyFlat_adjoinOf (A : FrobRing p) (y : A) :
    (Hom.bar ⟨adjoinOf A y, adjoinOf_φ A y⟩).FaithfullyFlat := by
  have : Nonempty (Res p) := ⟨⟨0, fun _ => hp.out.pos⟩⟩
  have h1 : Module.FaithfullyFlat A (Pre A y) :=
    Module.FaithfullyFlat.of_linearEquiv _ _ (Ext.basis (cls A y)).repr
  have h2 := faithfullyFlat_quotient (A := A) (B := Pre A y) (Ideal.span {(p : A)})
  let β : Pre A y ⧸ (Ideal.span {(p : A)}).map (algebraMap A (Pre A y)) →+* Bar p (A.adjoin y) :=
    Ideal.quotientMap _ (preOf A y).toRingHom (by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_le,
        Set.singleton_subset_iff]
      change (preOf A y).toRingHom (p : Pre A y) ∈ Ideal.span {(p : A.adjoin y)}
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _)
  have hβ (x : Pre A y) : β (Ideal.Quotient.mk _ x) = (A.adjoin y).red (preOf A y x) := rfl
  have h3 : Function.Bijective β := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hβ, Ideal.Quotient.eq_zero_iff_dvd] at hx
      have h4 := dvd_of_preOf A y hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.map_span, Set.image_singleton, map_natCast,
        Ideal.mem_span_singleton]
      exact h4
    · intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨u, hu⟩ := exists_preOf A y x
      exact ⟨Ideal.Quotient.mk _ u, ((hβ u).trans ((bar_eq _ _).mpr hu).symm)⟩
  have h4 : Hom.bar ⟨adjoinOf A y, adjoinOf_φ A y⟩ = β.comp (Ideal.quotientMap
      ((Ideal.span {(p : A)}).map (algebraMap A (Pre A y)))
        (algebraMap A (Pre A y)) Ideal.le_comap_map) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [h4]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h2
    (RingHom.FaithfullyFlat.of_bijective h3)

private theorem Hom.bar_comp' {A B C : FrobRing p} (g : Hom B C) (f : Hom A B) :
    (g.comp f).bar = g.bar.comp f.bar := RingHom.ext fun x => Hom.bar_comp g f x

/-- **Adjoining finitely many rank-one `p`-th roots modulo `p` by a morphism faithfully flat modulo
`p`.** -/
private theorem exists_roots (S : Type) [Finite S] : ∀ (B : FrobRing p) (y : S → B),
    ∃ (B' : FrobRing p) (f : Hom B B') (b : S → B'), f.bar.FaithfullyFlat ∧
      (∀ s, B'.φ (b s) = b s ^ p) ∧ ∀ s, (p : B') ∣ b s ^ p - f (y s) := by
  induction S using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro B y
    obtain ⟨B', f, b, h1, h2, h3⟩ := ih B (y ∘ e)
    refine ⟨B', f, b ∘ e.symm, h1, fun s => h2 _, fun s => ?_⟩
    have h := h3 (e.symm s)
    rwa [Function.comp_apply, e.apply_symm_apply] at h
  | h_empty =>
    intro B y
    refine ⟨B, Hom.id B, fun s => s.elim, ?_, fun s => s.elim, fun s => s.elim⟩
    have h : (Hom.id B).bar = RingHom.id _ := RingHom.ext Hom.bar_id
    rw [h]
    exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
  | h_option ih =>
    intro B y
    obtain ⟨B', f, b, h1, h2, h3⟩ := ih B (fun s => y (some s))
    let ι : Hom B' (B'.adjoin (f (y none))) := ⟨adjoinOf B' _, adjoinOf_φ B' _⟩
    refine ⟨B'.adjoin (f (y none)), ι.comp f,
      fun s => s.elim (adjoinRoot B' (f (y none))) fun s => ι (b s), ?_, fun s => ?_, fun s => ?_⟩
    · rw [Hom.bar_comp']
      exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h1 (faithfullyFlat_adjoinOf B' _)
    · cases s with
      | none => exact adjoinRoot_φ B' _
      | some s =>
        change (B'.adjoin _).φ (ι (b s)) = ι (b s) ^ p
        rw [Hom.φ_apply, h2, map_pow]
    · cases s with
      | none => exact adjoinRoot_pow B' _
      | some s =>
        have h := map_dvd ι (h3 s)
        rwa [map_natCast, map_sub, map_pow] at h

end FrobRing

namespace FrameCover

open FrobRing SiteRings

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p} {I S : Type} [Fintype S]
  [DecidableEq S] (E : FrameCover p X I S) [Finite I]

/-- **For a frame cover with finite cover index, every site object admits a cover whose source maps
to `Q 0`.** -/
private theorem exists_cover (P : Obj p X) :
    ∃ (V : Obj p X) (v : V ⟶ P), Cov v ∧ Nonempty (V ⟶ E.Q 0) := by
  classical
  obtain ⟨n, b, hb, hcov⟩ := E.u_cover (pt P)
  choose i g hg using hcov
  choose B₁ h₁ e he using fun j => exists_etale_extension (rg P) (Localization.Away (b j))
  choose y hy using fun (j : Fin n) (s : S × Fin (0 + 1)) =>
    Ideal.Quotient.mk_surjective (e j (g j (E.z (i j) s)))
  choose B₂ f₂ c hf₂ hc₁ hc₂ using fun j => exists_roots (S × Fin (0 + 1)) (B₁ j) (y j)
  let x (j : Fin n) : Pt (E.z (i j)) (B₂ j) :=
    { g := (f₂ j).bar.comp ((e j).toRingHom.comp (g j))
      b := c j
      φ_b := hc₁ j
      g_z := fun s => by
        change (f₂ j).bar (e j (g j (E.z (i j) s))) = _
        rw [← hy, Hom.bar_mk, ← map_pow, eq_comm, bar_eq]
        exact hc₂ j s }
  let K (j : Fin n) : FrobRing.Hom (E.A (i j)) (B₂ j) := (E.hq (i j)).lift (x j)
  have hK (j) : (K j).bar.comp (E.q (i j)).g = (x j).g := RingHom.ext ((E.hq (i j)).lift_g (x j))
  let F : FrobRing.Hom (rg P) (FrobRing.pi B₂) := piLift fun j => (f₂ j).comp (h₁ j)
  have hF (j) : (piEval B₂ j).comp F = (f₂ j).comp (h₁ j) := rfl
  let G : FrobRing.Hom (E.AQ 0) (FrobRing.pi B₂) := piLift fun j => (K j).comp (piEval _ (i j))
  have hG (j) : (piEval B₂ j).comp G = (K j).comp (piEval _ (i j)) := rfl
  let gV : Spec (CommRingCat.of (Bar p (FrobRing.pi B₂))) ⟶ X.left := pull F.bar (pt P)
  have hGV : pull G.bar (E.gQ 0) = gV := by
    refine pull_pi_ext _ piEval_bar_bijective fun j => ?_
    rw [← pull_comp_bar, hG, pull_of_factor, hK, ← pull_comp_bar, hF]
    change pull ((f₂ j).bar.comp ((e j).toRingHom.comp (g j))) (E.u (i j)) = _
    rw [← pull_pull, ← pull_pull, hg, pull_pull, pull_pull]
    congr 1
    refine RingHom.ext fun x => ?_
    rw [Hom.bar_comp]
    exact congrArg (f₂ j).bar (he j x)
  let V : Obj p X := SiteRings.mk (FrobRing.pi B₂) gV
  let v : V ⟶ P := homMk ((toMk _ _).comp F) (by rw [pt_mk, ← pull_comp_bar])
  have hloc (j) : (h₁ j).bar = (e j).toRingHom.comp (algebraMap _ (Localization.Away (b j))) :=
    RingHom.ext fun x => (he j x).symm
  have hflat : F.bar.FaithfullyFlat := by
    refine faithfullyFlat_of_components _ (fun j => (piEval B₂ j).bar) piEval_bar_bijective
      (fun j => ?_) fun q => ?_
    · rw [hom_comp_bar, hF, Hom.bar_comp', hloc]
      refine RingHom.Flat.comp (RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective (e j).bijective))
        (hf₂ j).flat
      rw [RingHom.flat_algebraMap_iff]
      infer_instance
    · obtain ⟨j, hj⟩ : ∃ j, b j ∉ q.asIdeal := by
        by_contra h
        push Not at h
        refine q.2.ne_top (top_le_iff.mp (hb ▸ Ideal.span_le.mpr ?_))
        rintro _ ⟨j, rfl⟩
        exact h j
      refine ⟨j, ?_⟩
      have h1 : q ∈ Set.range (PrimeSpectrum.comap (algebraMap (Bar p (rg P))
          (Localization.Away (b j)))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (b j)) (b j)]
        exact hj
      obtain ⟨q₁, rfl⟩ := h1
      have h2 := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (hf₂ j)
      obtain ⟨q₂, hq₂⟩ := h2.2 (PrimeSpectrum.comap (e j).symm.toRingHom q₁)
      refine ⟨q₂, ?_⟩
      rw [hom_comp_bar, hF, Hom.bar_comp', hloc, PrimeSpectrum.comap_comp_apply, hq₂,
        ← PrimeSpectrum.comap_comp_apply]
      congr 1
      refine RingHom.ext fun x => ?_
      exact (e j).symm_apply_apply _
  refine ⟨V, v, ?_, ⟨toMkHom _ _ ((toMk _ gV).comp G) ?_⟩⟩
  · have h1 : (mor v).bar = (toMk (FrobRing.pi B₂) gV).bar.comp F.bar := Hom.bar_comp' _ _
    change (mor v).bar.FaithfullyFlat
    rw [h1]
    refine RingHom.FaithfullyFlat.stableUnderComposition _ _ hflat
      (RingHom.FaithfullyFlat.of_bijective ⟨?_, ?_⟩)
    · intro x y h
      have h1 := congrArg (ofMk (FrobRing.pi B₂) gV).bar h
      rw [← Hom.bar_comp, ← Hom.bar_comp] at h1
      have h2 : (ofMk (FrobRing.pi B₂) gV).comp (toMk _ gV) = Hom.id _ :=
        DFunLike.ext _ _ fun x => rfl
      rwa [h2, Hom.bar_id, Hom.bar_id] at h1
    · intro y
      refine ⟨(ofMk (FrobRing.pi B₂) gV).bar y, ?_⟩
      rw [← Hom.bar_comp]
      have h2 : (toMk (FrobRing.pi B₂) gV).comp (ofMk _ gV) = Hom.id _ :=
        DFunLike.ext _ _ fun x => rfl
      rw [h2, Hom.bar_id]
  · rw [pull_comp_bar, hGV]
    exact (pt_mk _ _).symm

/-- For a frame cover with finite cover index, every object has a covering sieve whose arrows have
sources mapping to the covering object. -/
private theorem exists_sieve (P : Obj p X) :
    ∃ R ∈ topology p X P, ∀ (V : Obj p X) (v : V ⟶ P), R v → Nonempty (V ⟶ E.Q 0) := by
  obtain ⟨V, v, hv, ⟨f⟩⟩ := E.exists_cover P
  refine ⟨Sieve.generate (Presieve.singleton v), (coverData p X).mem v hv _
    (Sieve.le_generate _ _ _ (Presieve.singleton_self v)), ?_⟩
  rintro W _ ⟨_, g, _, ⟨-⟩, rfl⟩
  exact ⟨g ≫ f⟩

end FrameCover

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Prismatic cohomology modulo `p` as the cohomology of a Čech complex

For a `FrameCover p X I S` with finite `I`, in every degree `n : ℤ` the cohomology of the cone of
multiplication by `p` on the complex computing prismatic cohomology is additively isomorphic to the
cohomology of the Čech complex of the universal framed-point rings reduced modulo `p`
(`FrameCover.siteEquiv`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticCohomology

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing SiteRings

section Instances

variable (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p)

private theorem preservesLimitsForget :
    PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} ℤ_[p])) :=
  ModuleCat.forget_preservesLimitsOfSize.{0, 1, 1, 0}

private theorem wEqualsLocallyBijective :
    (topology p X).WEqualsLocallyBijective (ModuleCat.{1} ℤ_[p]) := by
  have := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0} (R := ℤ_[p])
  have := ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} ℤ_[p]
  have : PreservesFilteredColimitsOfSize.{1, 1} (forget (ModuleCat.{1} ℤ_[p])) :=
    comp_preservesFilteredColimits.{1, 1} (forget₂ _ AddCommGrpCat.{1}) (forget _)
  infer_instance

end Instances

namespace FrameCover

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p} {I S : Type} [Fintype S]
  [DecidableEq S] (E : FrameCover p X I S) [Finite I]

/-- Sections of the structure presheaf over the powers of the covering object. -/
private def secQ (a : ℕ) : E.AQ a ≃+ (structurePresheaf p X).obj (op (E.Q a)) :=
  (AddEquiv.ulift.symm : (∀ i : Fin (a + 1) → I, E.A i) ≃+ ULift.{1} (∀ i : Fin (a + 1) → I, E.A i))

private theorem map_secQ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (x : E.AQ b) :
    (structurePresheaf p X).map (E.nerve.map θ).op (E.secQ b x) = E.secQ a (E.QR θ x) := by
  rw [nerve_map]
  rfl

/-- The reduction of the sections of the structure presheaf over the powers of the covering
object. -/
private def redQ (a : ℕ) :
    (structurePresheaf p X).obj (op (E.Q a)) →+ ∀ i : Fin (a + 1) → I, Bar p (E.A i) :=
  (AddMonoidHom.mk' (fun (x : E.AQ a) (i : Fin (a + 1) → I) => (E.A i).red (x i)) fun x y =>
    funext fun i => map_add (E.A i).red (x i) (y i)).comp (E.secQ a).symm.toAddMonoidHom

private theorem redQ_secQ (a : ℕ) (x : E.AQ a) (i : Fin (a + 1) → I) :
    E.redQ a (E.secQ a x) i = (E.A i).red (x i) := rfl

private theorem redQ_nsmul (a : ℕ) (x) : E.redQ a (p • x) = 0 := by
  obtain ⟨x, rfl⟩ := (E.secQ a).surjective x
  funext i
  rw [map_nsmul]
  change p • E.redQ a _ i = 0
  rw [redQ_secQ, ← map_nsmul, Ideal.Quotient.eq_zero_iff_dvd, nsmul_eq_mul]
  exact dvd_mul_right _ _

private theorem redQ_surjective (a : ℕ) : Function.Surjective (E.redQ a) := by
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨E.secQ a x, funext fun i => (E.redQ_secQ a x i).trans (hx i)⟩

private theorem exists_of_redQ (a : ℕ) (x) (hx : E.redQ a x = 0) : ∃ y, p • y = x := by
  obtain ⟨x, rfl⟩ := (E.secQ a).surjective x
  have h (i : Fin (a + 1) → I) : (p : E.A i) ∣ x i :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mp ((E.redQ_secQ a x i).symm.trans (congrFun hx i))
  choose y hy using h
  let y' : E.AQ a := y
  have hy' : p • y' = x := (nsmul_eq_mul _ _).trans (funext fun i => (hy i).symm)
  exact ⟨E.secQ a y', by rw [← map_nsmul, hy']⟩

private theorem nsmul_sec_eq_zero (a : ℕ) (x : (structurePresheaf p X).obj (op (E.Q a)))
    (hx : p • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (E.secQ a).surjective x
  rw [← map_nsmul] at hx
  have h := (E.secQ a).injective (hx.trans (map_zero (E.secQ a)).symm)
  rw [nsmul_eq_mul] at h
  rw [(E.AQ a).torsionFree x h, map_zero]

/-- The comparison on a column. -/
private def redCol (a : ℕ) : Gdg.Hom (NCx.two ((structurePresheaf p X).obj (op (E.Q a))) p)
    (Gdg.pi fun i : Fin (a + 1) → I => E.red0.G i) where
  f := (E.redQ a).comp (AddMonoidHom.snd _ _)
  f_mem _ _ hx i h := congrFun ((congrArg (E.redQ a) (hx.2 h)).trans (map_zero (E.redQ a))) i
  f_d x := E.redQ_nsmul a x.1

private theorem redCol_qi (a : ℕ) : (E.redCol a).QI := by
  have h1 := NCx.twoRed_qi p (E.redQ a) (E.redQ_nsmul a) (E.redQ_surjective a) (E.exists_of_redQ a)
    (E.nsmul_sec_eq_zero a)
  let ι : Gdg.Hom (Gdg.deg0 (∀ i : Fin (a + 1) → I, Bar p (E.A i)))
      (Gdg.pi fun i : Fin (a + 1) → I => E.red0.G i) :=
    { f := AddMonoidHom.id _
      f_mem := fun k x hx i h => congrFun (hx h) i
      f_d := fun x => rfl }
  have h2 : ι.QI := Gdg.Hom.QI.of_bijective Function.injective_id fun k y hy =>
    ⟨y, fun h => funext fun i => hy i h, rfl⟩
  exact h2.comp h1

private theorem redQ_cd (a : ℕ) (y : (structurePresheaf p X).obj (op (E.Q a))) :
    E.redQ (a + 1) (E.nerve.cd (structurePresheaf p X) a y) = E.red0.cd a (E.redQ a y) := by
  obtain ⟨y, rfl⟩ := (E.secQ a).surjective y
  have h : E.nerve.cd (structurePresheaf p X) a (E.secQ a y) =
      E.secQ (a + 1) (∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • E.QR j.succAbove y) := by
    refine (E.nerve.cd_apply _ _ _).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    exact congrArg _ (E.map_secQ _ _)
  refine (congrArg (E.redQ (a + 1)) h).trans (funext fun i => ?_)
  rw [redQ_secQ]
  have h2 : (∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • E.QR j.succAbove y) i =
      ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • E.QR j.succAbove y i := Finset.sum_apply i _ _
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  rfl

/-- The comparison from the Čech sequence of two-term multiplication-by-`p` complexes of
structure-presheaf sections to the Čech sequence of their reductions modulo `p`. -/
private def redMap : Gdg.Seq.Map (twoSeq p E.nerve (structurePresheaf p X)) E.red0.seq where
  φ a := (E.redCol a).twist ((-1) ^ a)
  φ_h a x := E.redQ_cd a x.2

private theorem redMap_qi : E.redMap.tot.QI := Gdg.Seq.qi_tot _ fun a => (E.redCol_qi a).twist _

/-- **For a frame cover with finite cover index, the degreewise additive comparison between derived
reduction modulo `p` of prismatic cohomology and the Čech complex of the reduced universal
framed-point rings.** -/
theorem siteEquiv (n : ℤ) : Nonempty (PrincipalIdealFormality.Coh
    (CochainComplex.mappingCone ((p : ℤ_[p]) • 𝟙 (complex p X))) n ≃+ E.red0.seq.tot.Coh n) := by
  have := wEqualsLocallyBijective p X
  have hpl := preservesLimitsForget p
  have : ∀ F : (Obj p X)ᵒᵖ ⥤ ModuleCat.{1} ℤ_[p],
      PreservesLimit F (forget (ModuleCat.{1} ℤ_[p])) := by
    intro F
    infer_instance
  let Q := resolution p X
  obtain ⟨φ, hφ⟩ := exists_globalHom Q.cocomplex p E.nerve (fun q => Q.injective q) (fun _ _ => rfl)
    E.exists_sieve
  have hη := isSectionwiseResolution_aug (coverData p X) (structurePresheaf p X)
    isSheaf_structurePresheaf (fun v hv => good_structurePresheaf v hv) Q
  have hψ := twoToCone_qi p E.nerve hη
  let K₀ := ((globalSections p X).mapHomologicalComplex _).obj Q.cocomplex
  let e₁ : (NCx.cone (NCx.ofModule K₀) p).Coh n ≃+ PrincipalIdealFormality.Coh
      (CochainComplex.mappingCone ((p : ℤ_[p]) • 𝟙 (complex p X))) n :=
    NCx.coneEquiv K₀ (p : ℤ_[p]) p rfl n
  exact ⟨e₁.symm.trans ((hφ.equiv _ n).trans ((hψ.equiv _ n).symm.trans (E.redMap_qi.equiv _ n)))⟩

end FrameCover

end MathlibExt.CrystallineComparison.Internal

end
