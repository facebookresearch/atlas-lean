/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.SLTwoZModSurjective
import Mathlib.Tactic

namespace MetaMathlibExt
open Matrix Set Topology Filter
open scoped MatrixGroups RestrictedProduct
noncomputable section
local notation "ι" => Fin 2
local notation "places" => Nat.Primes
public instance conradProjectivePrime (v : places) : Fact v.val.Prime := ⟨v.2⟩
public instance projectiveFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev inc (v : places) := PadicInt.Coe.ringHom (p:=v.val)
/-- The integral projective subgroup at a rational prime. -/
public def conradProjectiveIntegers (v : places) : Subgroup PGL(2,ℚ_[v.val]) :=
  ((ProjGenLinGroup.mk (n:=ι)).comp
    (GeneralLinearGroup.map (PadicInt.Coe.ringHom (p:=v.val)))).range
/-- The standard quotient topology in local projective matrix coordinates. -/
public instance conradProjectiveTopology (v : places) : TopologicalSpace PGL(2,ℚ_[v.val]) :=
  inferInstanceAs (TopologicalSpace (GL ι ℚ_[v.val] ⧸ Subgroup.center (GL ι ℚ_[v.val])))
private lemma mkOpen (v : places) : IsOpenMap (ProjGenLinGroup.mk (n:=ι) (R:=ℚ_[v.val])) :=
  QuotientGroup.isOpenMap_coe
private lemma integralGL (v : places) (g : GL ι ℚ_[v.val]) :
    g ∈ (GeneralLinearGroup.map (n:=ι) (inc v)).range ↔
    (∀ i j, g i j ∈ PadicInt.subring v.val) ∧ ∀ i j, g⁻¹ i j ∈ PadicInt.subring v.val := by
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨fun i j ↦ (z i j).2,fun i j ↦ (z⁻¹ i j).2⟩
  · rintro ⟨h,k⟩
    let m : Matrix ι ι ℤ_[v.val] := fun i j ↦ ⟨_,h i j⟩
    let n : Matrix ι ι ℤ_[v.val] := fun i j ↦ ⟨_,k i j⟩
    have inj : Function.Injective ((inc v).mapMatrix : Matrix ι ι ℤ_[v.val] →+* _) := by
      intro a b h; apply Matrix.ext; intro i j
      exact PadicInt.ext (congrArg (fun t : Matrix ι ι ℚ_[v.val] ↦ t i j) h)
    have m' : (inc v).mapMatrix m=g.val := rfl; have n' : (inc v).mapMatrix n=g.inv := rfl
    refine ⟨⟨m,n,?_,?_⟩,Units.ext rfl⟩
    · apply inj; rw [map_mul,map_one,m',n',g.val_inv]
    · apply inj; rw [map_mul,map_one,m',n',g.inv_val]
private lemma localOpen (v : places) :
    IsOpen (conradProjectiveIntegers v : Set PGL(2,ℚ_[v.val])) := by
  have isO : IsOpen (PadicInt.subring v.val : Set ℚ_[v.val]) := by
    convert IsUltrametricDist.isOpen_closedBall (x:=(0:ℚ_[v.val])) (r:=(1:ℝ)) (by norm_num) using 1
    ext x; simp [Metric.mem_closedBall,PadicInt.mem_subring_iff]
  let H := (GeneralLinearGroup.map (n:=ι) (inc v)).range
  have eq : (H : Set (GL ι ℚ_[v.val])) = {g | ∀ i j, g i j ∈ PadicInt.subring v.val} ∩
      {g | ∀ i j, g⁻¹ i j ∈ PadicInt.subring v.val} := Set.ext (integralGL v)
  have ho : IsOpen (H : Set (GL ι ℚ_[v.val])) := by
    have entry (i j : ι) : Continuous (fun g : GL ι ℚ_[v.val] ↦ g.val i j) := by
      have co : Continuous (fun g : GL ι ℚ_[v.val] ↦ (g.val : Matrix ι ι ℚ_[v.val])) :=
        Units.continuous_val
      exact (continuous_apply j).comp ((continuous_apply i).comp co)
    have inverse (i j : ι) : Continuous (fun g : GL ι ℚ_[v.val] ↦ g.inv i j) := by
      have co : Continuous (fun g : GL ι ℚ_[v.val] ↦ (g.inv : Matrix ι ι ℚ_[v.val])) :=
        Units.continuous_coe_inv
      exact (continuous_apply j).comp ((continuous_apply i).comp co)
    rw [eq]; apply IsOpen.inter <;> simp only [Set.ofPred_forall]
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isO.preimage (entry i j)
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isO.preimage (inverse i j)
  have eqH : ProjGenLinGroup.mk '' (H : Set (GL ι ℚ_[v.val])) = conradProjectiveIntegers v :=
    (Set.range_comp _ _).symm
  exact eqH ▸ mkOpen v _ ho

/-- The restricted product with respect to the integral projective subgroups. -/
public abbrev conradProjectiveAdeles :=
  Πʳ v : places, [PGL(2,ℚ_[v.val]), conradProjectiveIntegers v]
private lemma away (r : ℚ) : ∀ᶠ v : places in cofinite, (r:ℚ_[v.val]) ∈ PadicInt.subring v.val := by
  have F : {v : places | v.val ≤ r.den}.Finite :=
    (Set.finite_Iic r.den).preimage Subtype.val_injective.injOn
  filter_upwards [F.compl_mem_cofinite] with v hv
  apply Padic.norm_rat_le_one; exact fun hd ↦ hv (Nat.le_of_dvd r.den_pos hd)
private lemma diag_mem (g : PGL(2,ℚ)) : ∀ᶠ v : places in cofinite,
    ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g ∈ conradProjectiveIntegers v := by
  obtain ⟨m,rfl⟩ := ProjGenLinGroup.mk_surjective g
  have ea (x : GL ι ℚ) : ∀ᶠ v : places in cofinite,
      ∀ i j, (x i j : ℚ_[v.val])∈PadicInt.subring v.val :=
    (Filter.eventually_all).mpr fun i ↦ (Filter.eventually_all).mpr fun j ↦ away _
  filter_upwards [ea m,ea m⁻¹] with v h k
  have T := (integralGL v (GeneralLinearGroup.map (Rat.castHom ℚ_[v.val]) m)).2 ⟨h,k⟩
  obtain ⟨x,e⟩ := T; exact ⟨x,congrArg ProjGenLinGroup.mk e⟩

/-- The rational diagonal, as projective rather than linear matrices. -/
public def conradProjectiveDiagonal : PGL(2,ℚ) →* conradProjectiveAdeles where
  toFun g := ⟨_,diag_mem g⟩
  map_one' := by
    apply Subtype.ext; funext v; exact map_one (ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]))
  map_mul' g h := by
    apply Subtype.ext; funext v; exact map_mul (ProjGenLinGroup.map (Rat.castHom ℚ_[v.val])) _ _

/-- The integral projective subgroup is open for the quotient topology. -/
public theorem isOpen_conradProjectiveIntegers (v : places) :
    IsOpen (conradProjectiveIntegers v : Set PGL(2,ℚ_[v.val])) :=
  localOpen v

/-- A rational projective matrix is integral at all but finitely many primes. -/
public theorem eventually_map_mem_conradProjectiveIntegers (g : PGL(2,ℚ)) :
    ∀ᶠ v : places in cofinite,
      ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g ∈ conradProjectiveIntegers v :=
  diag_mem g

private lemma diagApply (g : PGL(2,ℚ)) (v : places) :
    conradProjectiveDiagonal g v = ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g :=
  rfl

/-- The component of the rational diagonal at a prime is the image of the matrix there. -/
public theorem conradProjectiveDiagonal_apply (g : PGL(2,ℚ)) (v : places) :
    conradProjectiveDiagonal g v = ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g :=
  diagApply g v

private lemma det_square_scale {R : Type*} [CommRing R] {m n : GL ι R}
    (h : ProjGenLinGroup.mk m = ProjGenLinGroup.mk n) : ∃ u : Rˣ, n.det=m.det*u^2 := by
  obtain ⟨u,eq⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  exact ⟨u,by rw [←eq,map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin]⟩
private lemma parity (m : GL ι ℚ) (h : ∀ v, conradProjectiveDiagonal (ProjGenLinGroup.mk m) v ∈
    conradProjectiveIntegers v) : IsSquare (m.det:ℚ) ∨ IsSquare (-(m.det:ℚ)) := by
  have even (v : places) : Even (padicValRat v.val (m.det:ℚ)) := by
    obtain ⟨x,hx⟩ := h v
    obtain ⟨u,eq⟩ := det_square_scale (show ProjGenLinGroup.mk (GeneralLinearGroup.map (inc v) x) =
      ProjGenLinGroup.mk (GeneralLinearGroup.map (Rat.castHom ℚ_[v.val]) m) from hx)
    rw [GeneralLinearGroup.map_det,GeneralLinearGroup.map_det] at eq
    have E := congrArg Units.val eq
    change ((m.det:ℚ):ℚ_[v.val])=((x.det:ℤ_[v.val]):ℚ_[v.val])*(u:ℚ_[v.val])^2 at E
    have unitval : Padic.valuation ((x.det:ℤ_[v.val]):ℚ_[v.val])=0 := by
      have nz := (PadicInt.coe_ne_zero.mpr x.det.ne_zero)
      have n := Padic.norm_eq_zpow_neg_valuation nz
      have nr : ‖((x.det:ℤ_[v.val]):ℚ_[v.val])‖=1 := PadicInt.norm_units x.det
      rw [nr] at n; apply neg_eq_zero.mp
      have big : (1:ℝ)<v.val := by exact_mod_cast v.2.one_lt
      apply (zpow_right_strictMono₀ big).injective
      simpa only [zpow_zero] using n.symm
    rw [←Padic.valuation_ratCast,E,Padic.valuation_mul (PadicInt.coe_ne_zero.mpr x.det.ne_zero)
      (pow_ne_zero _ u.ne_zero),unitval,zero_add,Padic.valuation_pow]
    exact ⟨_,by ring⟩
  rcases le_total 0 (m.det:ℚ) with pos|neg
  · exact Or.inl (Rat.isSquare_iff_even_factorization.mpr ⟨pos,fun p hp ↦ even ⟨p,hp⟩⟩)
  · apply Or.inr; apply Rat.isSquare_iff_even_factorization.mpr
    exact ⟨neg_nonneg.mpr neg,fun p hp ↦ by simpa using even ⟨p,hp⟩⟩
private abbrev F₅ := ZMod 5
private def sign5 : PGL(2,F₅) →* F₅ˣ :=
  ProjGenLinGroup.lift ((powMonoidHom 2).comp GeneralLinearGroup.det) (by
    apply MonoidHom.ext; intro u
    change (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι u))^2=1
    rw [GeneralLinearGroup.det_scalar,Fintype.card_fin]; exact (by decide : ∀ u : F₅ˣ, (u^2)^2=1) u)
private lemma red_image : (ProjGenLinGroup.map (n:=ι) (Int.castRingHom F₅)).range = sign5.ker ∧
    Matrix.ProjectiveSpecialLinearGroup.toPGL.range=sign5.ker ∧ sign5.ker.index=2 := by
  let red := ProjGenLinGroup.map (n:=ι) (Int.castRingHom F₅)
  let P := Matrix.ProjectiveSpecialLinearGroup.toPGL (n:=ι) (R:=F₅)
  have incl : red.range ≤ sign5.ker := by
    rintro _ ⟨g,rfl⟩; obtain ⟨m,rfl⟩ := ProjGenLinGroup.mk_surjective g
    change ((GeneralLinearGroup.map (Int.castRingHom F₅) m).det)^2=1
    rw [GeneralLinearGroup.map_det]; rcases Int.units_eq_one_or m.det with e|e <;> rw [e] <;> decide
  have back : sign5.ker ≤ P.range := by
    intro g hg; obtain ⟨m,rfl⟩ := ProjGenLinGroup.mk_surjective g; change m.det^2=1 at hg
    obtain ⟨a,ha⟩ := (by decide : ∀ d : F₅ˣ, d^2=1 → ∃ a : F₅ˣ, d*a^2=1) m.det hg
    let n := m*GeneralLinearGroup.scalar ι a
    have he : n.det=1 := by
      rw [show n=m*_ from rfl,map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin]; exact ha
    let s : SL(2,F₅) := ⟨n.val,congrArg Units.val he⟩
    refine ⟨QuotientGroup.mk s,?_⟩
    change ProjGenLinGroup.mk s.toGL=ProjGenLinGroup.mk m
    rw [show s.toGL=n from Units.ext rfl,show n=m*_ from rfl,map_mul,
      ProjGenLinGroup.mk_scalar,mul_one]
  have lift : P.range ≤ red.range := by
    rintro _ ⟨x,rfl⟩; obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m,hm⟩ := Matrix.SpecialLinearGroup.map_intCastRingHom_zmod_surjective 5 g
    refine ⟨ProjGenLinGroup.mk m.toGL,?_⟩
    change ProjGenLinGroup.mk (GeneralLinearGroup.map (Int.castRingHom F₅) m.toGL) =
      ProjGenLinGroup.mk g.toGL
    rw [←hm]; apply congrArg ProjGenLinGroup.mk; apply Units.ext; rfl
  refine ⟨le_antisymm incl (back.trans lift),le_antisymm (lift.trans incl) back,?_⟩
  rw [Subgroup.index_ker]
  have eq : sign5.range = MonoidHom.range (powMonoidHom (α:=F₅ˣ) 2) := by
    ext u; constructor
    · rintro ⟨g,rfl⟩; obtain ⟨m,rfl⟩ := ProjGenLinGroup.mk_surjective g; exact ⟨m.det,rfl⟩
    · rintro ⟨v,rfl⟩; obtain ⟨m,hm⟩ := GeneralLinearGroup.det_surjective (n:=ι) v
      exact ⟨ProjGenLinGroup.mk m,show m.det^2=v^2 by rw [hm]⟩
  rw [eq]; let H := (powMonoidHom (α:=F₅ˣ) 2).range
  let e : H ≃ {x : F₅ˣ // ∃ u : F₅ˣ, u^2=x} := Equiv.refl _
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; decide

private abbrev five : places := ⟨5,by decide⟩
private def bad := ProjGenLinGroup.mk '' {m : GL ι ℚ_[5] | ‖(m.det:ℚ_[5])-2‖<1}
private instance conradProjectiveFiveTopology : TopologicalSpace PGL(2,ℚ_[5]) :=
  conradProjectiveTopology five
private lemma badOpen : IsOpen bad := by
  apply mkOpen five; apply isOpen_lt _ continuous_const
  have co : Continuous (fun m : GL ι ℚ_[5] ↦ (m.val : Matrix ι ι ℚ_[5])) :=
        Units.continuous_val
  exact (co.matrix_det.sub continuous_const).norm
private lemma not_close (y d : ℚ_[5]) (h : d = y ^ 2 ∨ d = -(y ^ 2)) : ¬‖d-2‖<1 := by
  intro near
  have lim : ‖d‖≤1 := by
    have b := Padic.nonarchimedean (d-2) (2:ℚ_[5]); rw [sub_add_cancel] at b
    exact b.trans (max_le near.le (show ‖(2:ℚ_[5])‖≤1 from (2:ℤ_[5]).2))
  have sy : ‖y‖≤1 := by
    have hd : ‖d‖=‖y‖^2 := by rcases h with h|h <;> simp [h]
    rw [hd] at lim; nlinarith [norm_nonneg y]
  let t : ℤ_[5] := ⟨y,sy⟩; let s : ℤ_[5] := ⟨d,lim⟩
  have mod : PadicInt.toZMod s=2 := by
    rw [←sub_eq_zero,←map_ofNat PadicInt.toZMod 2,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,←PadicInt.norm_lt_one_iff_dvd]
    exact near
  rcases h with h|h
  · have es : s=t^2 := PadicInt.ext h
    rw [es,map_pow] at mod; exact (by decide : ∀ u : F₅, u^2≠2) _ mod
  · have es : s= -(t^2) := PadicInt.ext h
    rw [es,map_neg,map_pow] at mod; exact (by decide : ∀ u : F₅, -(u^2)≠2) _ mod

/-- **An open determinant class at five misses every rational projective matrix.**
The image of $\mathrm{PGL}_2(\mathbb Z)$ in $\mathrm{PGL}_2(\mathbb F_5)$ is $\mathrm{PSL}_2(\mathbb
F_5)$, of index two. Requiring integrality at all finite primes and a nonsquare determinant residue
at five defines an open subset of $\mathrm{PGL}_2(\mathbb A_f)$ containing no element of
$\mathrm{PGL}_2(\mathbb Q)$, so strong approximation fails for $\mathrm{PGL}_2$.

Source: posed as an exercise in Brian Conrad, Stanford Math 248B, Homework 5, Exercise 2(iii),
p. 1, <https://math.stanford.edu/~conrad/248BPage/homework/hmwk5.pdf#page=1>. The dimension-two
calculation at five is derived here; the surjectivity of $\mathrm{SL}_2(\mathbb
Z)\to\mathrm{SL}_2(\mathbb F_5)$ is taken as known. -/
public theorem projective_adelic_determinant_at_five :
    let red := ProjGenLinGroup.map (n:=ι) (Int.castRingHom (ZMod 5))
    let v : Nat.Primes := ⟨5,by decide⟩
    let W : Set conradProjectiveAdeles := {x | (∀ p, x p ∈ conradProjectiveIntegers p) ∧
      ∃ m : GL ι ℚ_[5], x v=ProjGenLinGroup.mk m ∧ ‖(m.det:ℚ_[5])-2‖<1}
    red.range=(Matrix.ProjectiveSpecialLinearGroup.toPGL (n:=ι) (R:=ZMod 5)).range ∧
    red.range.index=2 ∧ IsOpen W ∧ W.Nonempty ∧ Disjoint W (Set.range conradProjectiveDiagonal) ∧
    ¬DenseRange conradProjectiveDiagonal := by
  classical
  intro red v W
  obtain ⟨h1,h2,index⟩ := red_image
  have openW : IsOpen W := by
    convert (RestrictedProduct.isOpen_forall_mem
      (R:=fun p : places ↦ Matrix.ProjGenLinGroup (Fin 2) ℚ_[p.val]) localOpen).inter
      (badOpen.preimage (RestrictedProduct.continuous_eval (i:=v))) using 1
    ext x; change (_ ∧ _) ↔ (_ ∧ _); apply and_congr_right; intro _
    exact ⟨fun ⟨m,hm,hn⟩ ↦ ⟨m,hn,hm.symm⟩,fun ⟨m,hn,hm⟩ ↦ ⟨m,hm.symm,hn⟩⟩
  have hunit : IsUnit (2:ℤ_[5]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 2))
  obtain ⟨m,det⟩ := GeneralLinearGroup.det_surjective (n:=ι) hunit.unit
  let x := ProjGenLinGroup.mk (GeneralLinearGroup.map (inc v) m)
  have mem : x ∈ conradProjectiveIntegers v := ⟨m,rfl⟩
  let a (p : places) : PGL(2,ℚ_[p.val]) := if eq : p=v then eq ▸ x else 1
  have integ (p) : a p∈conradProjectiveIntegers p := by
    by_cases eq : p=v
    · subst p; simpa only [a,dite_eq_left rfl] using mem
    · simpa only [a,dite_eq_right eq] using (conradProjectiveIntegers p).one_mem
  have ne : W.Nonempty := by
    refine ⟨⟨a,Eventually.of_forall integ⟩,integ,GeneralLinearGroup.map (inc v) m,by simp [a,x],?_⟩
    rw [GeneralLinearGroup.map_det,det,Units.coe_map,hunit.unit_spec]
    change ‖(inc v) (2:ℤ_[v.val]) - 2‖ < 1; rw [map_ofNat,sub_self,norm_zero]; norm_num
  have dis : Disjoint W (Set.range conradProjectiveDiagonal) := by
    rw [Set.disjoint_left]; rintro _ ⟨H,m,eq,near⟩ ⟨g,rfl⟩
    obtain ⟨z,rfl⟩ := ProjGenLinGroup.mk_surjective g
    have E : ProjGenLinGroup.mk (GeneralLinearGroup.map (Rat.castHom ℚ_[5]) z) =
        ProjGenLinGroup.mk m := eq
    obtain ⟨u,hu⟩ := det_square_scale E
    rw [GeneralLinearGroup.map_det] at hu
    have e := congrArg Units.val hu
    change (m.det:ℚ_[5])=((z.det:ℚ):ℚ_[5])*(u:ℚ_[5])^2 at e
    rcases parity z H with ⟨y,hy⟩|⟨y,hy⟩
    · apply not_close ((y:ℚ_[5])*u) _ (Or.inl ?_) near
      rw [e,hy,Rat.cast_mul]; ring
    · apply not_close ((y:ℚ_[5])*u) _ (Or.inr ?_) near
      have sy : (z.det:ℚ)= -(y*y) := by linarith
      rw [e,sy,Rat.cast_neg,Rat.cast_mul]; ring
  exact ⟨h1.trans h2.symm,h1 ▸ index,openW,ne,dis,fun dense ↦ by
    obtain ⟨z,hz⟩ := dense.exists_mem_open openW ne
    exact Set.disjoint_left.mp dis hz ⟨z,rfl⟩⟩

end
end MetaMathlibExt
