/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import MathlibExt.NumberTheory.Padics.SquareClasses
import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Tactic

/-!
# Two excluded finite abelian Galois groups over the dyadic field

Quadratic characters yield distinct square classes. If three independent characters all
lift to order four, all dyadic square classes occur. The character cutting out the square
root of minus one then lifts, forcing minus one to be a sum of two dyadic squares.
-/

namespace MathlibExt.NumberTheory
open groupCohomology IntermediateField
open scoped BigOperators
noncomputable section
private abbrev Q := ℚ_[2]
private abbrev sqs := (powMonoidHom 2 : Qˣ →* Qˣ).range
private abbrev V (n m : ℕ) := Fin m → ZMod n

private def sgn (b : ZMod 2) : Qˣ := if b=0 then 1 else -1
private lemma cases₂ (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
private lemma sign_add (b c : ZMod 2) : sgn (b+c) = sgn b * sgn c := by
  rcases cases₂ b with rfl|rfl <;> rcases cases₂ c with rfl|rfl <;>
    simp [sgn,show (1:ZMod 2)+1=0 by decide]
private lemma sign_inj : Function.Injective sgn := by
  intro b c h
  rcases cases₂ b with rfl|rfl <;> rcases cases₂ c with rfl|rfl <;> try rfl
  all_goals have H := congrArg Units.val h; norm_num [sgn] at H
private def parity {n m : ℕ} (hn : 2 ∣ n) (a : V 2 m) (g : V n m) : ZMod 2 :=
  ∑ j, a j * ZMod.castHom hn (ZMod 2) (g j)
private lemma parity_add {n m : ℕ} (hn : 2 ∣ n) (a : V 2 m) (g h : V n m) :
    parity hn a (g+h) = parity hn a g + parity hn a h := by
  simp only [parity,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
private lemma parity_eval {n m : ℕ} (hn : 2 ∣ n) (a : V 2 m) (j : Fin m) :
    parity hn a (Pi.single j (1 : ZMod n)) = a j := by
  classical
  rw [parity,Finset.sum_eq_single j]; swap
  · intro b _ h; simp [Pi.single_eq_of_ne h]
  · simp [ZMod.cast_one hn]
  · simp [ZMod.cast_one hn]

variable {L : Type*} [Field L] [Algebra Q L] [FiniteDimensional Q L] [IsGalois Q L]
private abbrev liftQ := Units.map (algebraMap Q L).toMonoidHom

private lemma quadraticEigen {n m : ℕ} (hn : 2 ∣ n)
    (e : Gal(L/Q) ≃* Multiplicative (V n m)) (a : V 2 m) :
    ∃ (u : Qˣ) (z : Lˣ), z ^ 2 = liftQ u ∧ ∀ g : Gal(L/Q),
      g (z:L) = algebraMap Q L (sgn (parity hn a (e g).toAdd) : Q) * (z:L) := by
  let f := fun g : Gal(L/Q) ↦ liftQ (L := L) (sgn (parity hn a (e g).toAdd))
  have coc : IsMulCocycle₁ f := by
    intro g h; apply Units.ext; change algebraMap Q L _ = g (algebraMap Q L _) * algebraMap Q L _
    rw [g.commutes]; simp [map_mul,parity_add,sign_add,mul_comm]
  obtain ⟨z,hz⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f coc
  have eig (g : Gal(L/Q)) : g (z:L) = algebraMap Q L (sgn (parity hn a (e g).toAdd):Q)*(z:L) := by
    have H := congrArg Units.val (eq_div_iff_mul_eq'.mp (hz g).symm); exact H.symm
  have fixed : (z:L)^2 ∈ Set.range (algebraMap Q L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := Q) _).mpr; intro g
    rw [map_pow,eig,mul_pow]; by_cases H : parity hn a (e g).toAdd = 0 <;> simp [sgn,H]
  obtain ⟨u,hu⟩ := fixed
  have nz : u ≠ 0 := by rintro rfl; exact (pow_ne_zero 2 z.ne_zero) (hu.symm.trans (map_zero _))
  exact ⟨Units.mk0 u nz,z,Units.ext hu.symm,eig⟩

omit [FiniteDimensional Q L] [IsGalois Q L] in
private lemma classInject {n m : ℕ} (hn : 2 ∣ n)
    (e : Gal(L/Q) ≃* Multiplicative (V n m)) (u : V 2 m → Qˣ) (z : V 2 m → Lˣ)
    (sq : ∀ a, z a ^ 2 = liftQ (u a))
    (eig : ∀ a (g : Gal(L/Q)), g (z a : L) =
      algebraMap Q L (sgn (parity hn a (e g).toAdd) : Q) * (z a : L)) :
    Function.Injective (fun a ↦ (QuotientGroup.mk (u a) : Qˣ ⧸ sqs)) := by
  intro a b h
  obtain ⟨t,ht⟩ := QuotientGroup.eq_iff_div_mem.mp h
  change t ^ 2 = u a / u b at ht
  have heq : z a ^ 2 = (liftQ t * z b)^2 := by
    rw [sq,mul_pow,sq,← map_pow,ht,map_div,div_mul_cancel]
  obtain H | H := Units.eq_or_eq_neg_of_sq_eq_sq _ _ heq <;>
    have W := congrArg Units.val H <;> change (z a:L) = _ at W
  all_goals
    funext j
    let g := e.symm (Multiplicative.ofAdd (Pi.single j (1:ZMod n)))
    have E := eig a g
    rw [W] at E
    simp only [Units.val_neg, Units.val_mul, liftQ,Units.coe_map] at E
    simp only [MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,map_neg,map_mul,
      AlgEquiv.commutes,eig] at E
    have sg : algebraMap Q L (sgn (parity hn b (e g).toAdd):Q) =
        algebraMap Q L (sgn (parity hn a (e g).toAdd):Q) := by
      have nz : algebraMap Q L (t:Q) ≠ 0 := (map_ne_zero _).mpr t.ne_zero
      grind [mul_ne_zero nz (z b).ne_zero]
    apply sign_inj; apply Units.ext; apply (algebraMap Q L).injective
    simpa [g,parity_eval] using sg.symm

private lemma noMinusSquareSum (a b : Q) : a^2+b^2 ≠ -1 := by
  intro h
  have H := (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (F := Q) (by norm_num)
    (-1) (-1)).mpr ⟨a,b,by simpa using h.symm⟩
  have J := padicHilbertSymbol.eq_formula_two (-1) (-1) 0 0 (-1) (-1) (by simp) (by simp)
  change padicHilbertSymbol 2 (-1) (-1) = 1 at H
  rw [J] at H; norm_num at H

private def weight (a : V 2 3) (g : V 4 3) : ZMod 4 := ∑ j, ((a j).val:ZMod 4)*g j
private lemma weight_add (a : V 2 3) (g h : V 4 3) : weight a (g+h)=weight a g+weight a h := by
  simp [weight,Pi.add_apply,mul_add,Finset.sum_add_distrib]
private lemma weight_red (a : V 2 3) (g : V 4 3) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (weight a g) = parity (by decide) a g := by
  simp only [weight,parity,map_sum,map_mul,map_natCast,ZMod.natCast_zmod_val]
private def phase (i : Lˣ) (j : ZMod 4) := i ^ j.val
omit [Algebra Q L] [FiniteDimensional Q L] [IsGalois Q L] in
private lemma phase_add (i : Lˣ) (hi : i ^ 4 = 1) (j k : ZMod 4) :
    phase i (j+k) = phase i j * phase i k := by
  rw [phase,phase,phase,←pow_add,ZMod.val_add]
  exact (pow_eq_pow_mod _ hi).symm

private lemma obstruction (comm : ∀ h k : Gal(L/Q), h*k=k*h)
    (g : Gal(L/Q) → ZMod 4) (add : ∀ u v, g (u*v)=g u+g v)
    (i : Lˣ) (sq : (i:L)^2 = -1)
    (eig : ∀ σ : Gal(L/Q), σ (i:L) = algebraMap Q L (sgn (ZMod.castHom (by decide : 2 ∣ 4)
      (ZMod 2) (g σ)):Q) * (i:L)) : False := by
  classical
  have charL : CharZero L := charZero_of_injective_algebraMap (algebraMap Q L).injective
  let red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have evenI (h : Gal(L/Q)) (hc : red (g h)=0) : h (i:L)=i := by
    have E := eig h; change h (i:L)=algebraMap Q L (sgn (red (g h)):Q)*(i:L) at E
    simpa [sgn,hc] using E
  have oddI (h : Gal(L/Q)) (hc : red (g h)≠0) : h (i:L) = -(i:L) := by
    have E := eig h; change h (i:L)=algebraMap Q L (sgn (red (g h)):Q)*(i:L) at E
    simpa [sgn,hc] using E
  have twice (d : ZMod 4) (h : red d ≠ 0) : d+d=2 := by
    exact (show ∀ j : ZMod 4, ZMod.cast j ≠ (0:ZMod 2) → j+j=2 by decide) d h
  have evenCases (d : ZMod 4) (h : red d = 0) : d=0 ∨ d=2 := by
    exact (show ∀ j : ZMod 4, ZMod.cast j = (0:ZMod 2) → j=0 ∨ j=2 by decide) d h
  have moved : ∃ τ, red (g τ) ≠ 0 := by
    by_contra! h
    obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := Q) (i:L)).mpr
      (fun σ ↦ evenI σ (h σ))
    apply noMinusSquareSum b 0
    have hsq : b^2 = -1 := (algebraMap Q L).injective (by simpa [hb] using sq)
    simp [hsq]
  obtain ⟨τ,hτ⟩ := moved
  have ti := oddI τ hτ
  have H4 : i^4=1 := Units.ext (by change (i:L)^4=1; linear_combination ((i:L)^2-1)*sq)
  let f := fun σ : Gal(L/Q) ↦ phase i (g σ)
  obtain ⟨z,hz⟩ : ∃ z, groupCohomology.Hilbert90.aux f z ≠ 0 :=
    Function.ne_iff.mp (groupCohomology.Hilbert90.aux_ne_zero f)
  let y := ∑ σ : Gal(L/Q), (f σ:L) * σ z
  have yn : y ≠ 0 := by
    simpa [y,Hilbert90.aux,Finsupp.linearCombination,Finsupp.sum_fintype] using hz
  have perm (h : Gal(L/Q)) (hc : red (g h)=0) : h y = (f h:L)⁻¹ * y := by
    have fixi := evenI h hc
    have e (σ : Gal(L/Q)) : h ((f σ:L)*σ z) = (f h:L)⁻¹ * ((f (h*σ):L)*(h*σ) z) := by
      have mapf : h (f σ:L) = (f σ:L) := by simp [f,phase,fixi]
      rw [map_mul,mapf,show f (h*σ)=f h*f σ from by simp [f,add,phase_add _ H4],Units.val_mul]
      change _ = _ * (_ * _ * h (σ z)); field_simp
    change h (∑ σ, (f σ:L)*σ z) = _
    simp_rw [map_sum,e]; rw [← Finset.mul_sum]
    congr 1; exact (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ ↦ rfl))
  have t2 : g (τ*τ)=2 := (add τ τ).trans (twice _ hτ)
  have anti : τ (τ y) = -y := by
    change (τ*τ) y = -y
    rw [perm _ (by rw [t2]; decide)]
    simp [f,t2,phase,sq,show (2:ZMod 4).val=2 by decide]
  let t := τ y / y
  have tn : t * τ t = -1 := by
    change τ y / y * τ (τ y / y) = -1
    rw [map_div₀,anti]; field_simp [yn,(map_ne_zero τ).mpr yn]
  have fixed (h : Gal(L/Q)) (hc : red (g h)=0) : h t=t := by
    have real : (f h:L) = 1 ∨ (f h:L) = -1 := by
      have H := evenCases _ hc
      rcases H with H|H <;> simp [f,H,phase,sq,show (2:ZMod 4).val=2 by decide]
    have commute' : h (τ y)=τ (h y) := congrArg (fun a : Gal(L/Q) ↦ a y) (comm h τ)
    change h (τ y / y)=_; rw [map_div₀,commute',perm _ hc]
    rcases real with hi|hi <;> simp [hi,t]
  have swap (h : Gal(L/Q)) (hc : red (g h)≠0) : h t=τ t := by
    have cancel : red (g (τ⁻¹*h)) = 0 := by
      have radd (h k) : red (g (h*k))=red (g h)+red (g k) := by rw [add,map_add]
      have one : red (g 1)=0 := by simpa using (radd 1 1)
      have inv := radd τ τ⁻¹; rw [mul_inv_cancel,one] at inv
      rw [radd]; have ht' := (cases₂ _).resolve_left hτ; have hh' := (cases₂ _).resolve_left hc
      grind
    have H := congrArg τ (fixed _ cancel); simpa [← AlgEquiv.mul_apply] using H
  have allfix (h : Gal(L/Q)) : h (t+τ t)=t+τ t ∧ h ((t-τ t)/(i:L))=(t-τ t)/(i:L) := by
    have tt : τ (τ t)=t := by
      change (τ*τ) t=t; exact fixed _ (by rw [t2]; decide)
    have cc : h (τ t)=τ (h t) := congrArg (fun a : Gal(L/Q) ↦ a t) (comm h τ)
    by_cases hc : red (g h)=0
    · have hi := evenI h hc
      simp [cc,fixed _ hc,hi]
    · have hi := oddI h hc
      constructor
      · simpa only [map_add,cc,swap _ hc,tt] using add_comm (τ t) t
      · rw [map_div₀,map_sub,cc,swap _ hc,tt,hi,div_neg,←neg_div,neg_sub]
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := Q) _).mpr (fun h ↦ (allfix h).1)
  obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := Q) _).mpr (fun h ↦ (allfix h).2)
  have bprod : algebraMap Q L b * (i:L)=t-τ t := (eq_div_iff i.ne_zero).mp hb
  have bSq : (algebraMap Q L b)^2 = -(t-τ t)^2 := by
    have H := congrArg (fun x : L ↦ x^2) bprod
    change (algebraMap Q L b * (i:L))^2=(t-τ t)^2 at H
    rw [mul_pow,sq,mul_neg_one] at H; rw [←H,neg_neg]
  apply noMinusSquareSum (a/2) (b/2); apply (algebraMap Q L).injective
  rw [map_add,map_pow,map_pow,map_div₀,map_div₀,map_ofNat,map_neg,map_one,ha,div_pow,div_pow,bSq]
  field_simp; linear_combination 4*tn

/-- **Two abelian groups that cannot be Galois groups over the dyadic field.**
Neither the fourth power of the group of order two nor the third power of the cyclic
group of order four occurs as the group of a finite Galois extension of the 2-adic field.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 20,
Lemma 20.11, p. 4, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf>. -/
public theorem dyadic_galois_group_ne_c2_pow_four_and_c4_pow_three
    (L : Type*) [Field L] [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] :
    IsEmpty (Gal(L/ℚ_[2]) ≃* Multiplicative (Fin 4 → ZMod 2)) ∧
      IsEmpty (Gal(L/ℚ_[2]) ≃* Multiplicative (Fin 3 → ZMod 4)) := by
  classical
  have card : Nat.card (Qˣ ⧸ sqs) = 8 := Padic.card_units_quotient_squares_two
  have fin : Finite (Qˣ ⧸ sqs) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  constructor
  · refine ⟨fun e ↦ ?_⟩
    choose u z sq eig using quadraticEigen (by decide : 2 ∣ 2) e
    have h := Nat.card_le_card_of_injective _ (classInject (by decide) e u z sq eig)
    rw [Nat.card_fun, Nat.card_zmod,Nat.card_fin,card] at h; contradiction
  · refine ⟨fun e ↦ ?_⟩
    choose u z sq eig using quadraticEigen (by decide : 2 ∣ 4) e
    have inj := classInject (by decide) e u z sq eig
    have sur := ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,by
      rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin,card]; decide⟩).surjective
    obtain ⟨a,ha⟩ := sur (QuotientGroup.mk (-1:Qˣ))
    obtain ⟨v,hv⟩ := QuotientGroup.eq_iff_div_mem.mp ha
    change v^2=u a/(-1) at hv
    let i := z a / liftQ (L := L) v
    have isq : i^2 = -1 := by
      change (z a/liftQ v)^2 = _
      rw [div_pow,sq,←map_pow,hv,map_div]; simp [liftQ]
    have comm (h k : Gal(L/Q)) : h*k=k*h := e.injective (by rw [map_mul,map_mul,mul_comm])
    apply obstruction comm (fun g ↦ weight a (e g).toAdd) (by intro g h; simp [weight_add]) i
      (by exact congrArg Units.val isq)
    intro g; rw [weight_red]; simp only [i,Units.val_div_eq_div_val,liftQ,Units.coe_map]
    change g ((z a:L)/algebraMap Q L (v:Q)) =
      algebraMap Q L (sgn (parity (by decide) a (e g).toAdd):Q)*((z a:L)/algebraMap Q L (v:Q))
    rw [map_div₀,g.commutes,eig]; ring

end
end MathlibExt.NumberTheory
