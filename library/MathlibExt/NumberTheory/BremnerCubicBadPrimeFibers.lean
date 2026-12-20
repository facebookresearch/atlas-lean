/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open BigOperators Finset
private def a (i : Fin 4) : ℕ := ![5,9,10,12] i
/-- Bremner's cubic $5x^3+9y^3+10z^3+12w^3$. -/
public def bremnerForm {R : Type*} [CommRing R] (x : Fin 4 → R) : R :=
  5*x 0^3 + 9*x 1^3 + 10*x 2^3 + 12*x 3^3
private def valF (x : Fin 4 → ℕ) := ∑ i,a i * x i^3
private lemma castF {R : Type*} [CommRing R] (x : Fin 4 → ℕ) :
    (valF x:R)=bremnerForm (fun i ↦ (x i:R)) := by
  simp [valF,Fin.sum_univ_succ,bremnerForm,a]; ring
private abbrev Vec (m : ℕ) := Fin 4 → Fin m
private abbrev prim (p : ℕ) (x : Fin 4 → ℕ) := ∃ i, x i % p ≠ 0
private def good (p m : ℕ) (x : Fin 4 → ℕ) := prim p x ∧ valF x % m = 0
private abbrev Sol (p m : ℕ) := {x : Vec m // good p m (fun i ↦ (x i).val)}
private def size (p m : ℕ) := Nat.card (Sol p m)
private def grad (u : Fin 4 → ℕ) (i : Fin 4) := 3*a i*u i^2
private def shift (p : ℕ) (u : Fin 4 → ℕ) := if ∀ i, grad u i % p = 0 then p else 1
private def wt (p : ℕ) (u : Fin 4 → ℕ) :=
  if prim p u ∧ valF u % (p^2 * shift p u)=0 then shift p u else 0
private def linear (S : ℕ) (u : Fin 4 → ℕ) (i : Fin 4) := grad u i / S
private def quad (p S : ℕ) (u : Fin 4 → ℕ) (i : Fin 4) := 3*a i*u i*(p^2/S)
private def cub (p S : ℕ) (i : Fin 4) := a i*(p^4/S)
-- On a residue class modulo p squared, divide the Taylor expansion by p squared times S.
private def Q (p S : ℕ) (u x : Fin 4 → ℕ) := valF u/(p^2*S) +
  ∑ i, (linear S u i*x i+quad p S u i*x i^2+cub p S i*x i^3)
private lemma expand (p : ℕ) (u x : Fin 4 → ℕ) (S : ℕ) (hs : S ∣ p)
    (h : ∀ i, S ∣ grad u i) :
    valF (fun i ↦ u i+p^2*x i) = valF u + (p^2*S)*
      (∑ i, (linear S u i*x i+quad p S u i*x i^2+cub p S i*x i^3)) := by
  have a2 : S*(p^2/S)=p^2 := Nat.mul_div_cancel' (hs.trans (dvd_pow_self p (by decide)))
  have a4 : S*(p^4/S)=p^4 := Nat.mul_div_cancel' (hs.trans (dvd_pow_self p (by decide)))
  rw [Finset.mul_sum, valF,valF,← Finset.sum_add_distrib]; apply sum_congr rfl; intro i _
  have e := Nat.mul_div_cancel' (h i)
  dsimp [linear,quad,cub]; dsimp [grad] at e
  calc _ = a i*u i^3+p^2*(S*(grad u i/S))*x i+
      3*a i*u i*p^2*(S*(p^2/S))*x i^2+a i*p^2*(S*(p^4/S))*x i^3 := by
        rw [Nat.mul_div_cancel' (h i),a2,a4]; dsimp [grad]; ring
       _ = _ := by ring
private def chart (p T : ℕ) (u : Vec (p ^ 2)) (v : Vec T) :=
  fun i ↦ (u i).val + p ^ 2 * (v i).val
private abbrev chartGood (p T : ℕ) (u : Vec (p ^ 2)) :=
  {v : Vec T // good p (p ^ 2 * T) (chart p T u v)}
private lemma decompose (p T : ℕ) : size p (p^2*T)=∑ u : Vec (p^2),Nat.card (chartGood p T u) := by
  classical
  let e : Fin (p^2) × Fin T ≃ Fin (p^2*T) := (Equiv.prodComm ..).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm T (p^2))))
  let dec (x : Vec (p^2*T)) := ((fun i ↦ (e.symm (x i)).1),(fun i ↦ (e.symm (x i)).2))
  let join (u : Vec (p^2)) (v : Vec T) := fun i ↦ e (u i,v i)
  have hv (u : Vec (p^2)) (v : Vec T) (i) : (join u v i).val = chart p T u v i := rfl
  have lhs (x : Vec (p^2*T)) : join (dec x).1 (dec x).2=x := by funext i; exact e.apply_symm_apply _
  have rhs (u : Vec (p^2)) (v : Vec T) : dec (join u v)=(u,v) := by
    apply Prod.ext <;> funext i <;> simp [dec,join]
  let out (x : Sol p (p^2*T)) : Σ u : Vec (p^2),chartGood p T u :=
    ⟨(dec x.val).1,⟨(dec x.val).2,by
      change good _ _ (fun i ↦ (join (dec x.val).1 (dec x.val).2 i).val)
      rw [lhs]; exact x.property⟩⟩
  let back (x : Σ u : Vec (p^2),chartGood p T u) : Sol p (p^2*T) :=
    ⟨join x.1 x.2.val,x.2.property⟩
  have eqv : Sol p (p^2*T) ≃ Σ u : Vec (p^2),chartGood p T u :=
    { toFun := out, invFun := back, left_inv := fun x ↦ Subtype.ext (lhs _)
      right_inv := fun ⟨u,⟨v,hv⟩⟩ ↦ by
        have mk (w : Vec (p^2) × Vec T) (e : w=(u,v)) (h : good p (p^2*T) (chart p T w.1 w.2)) :
            (⟨w.1,⟨w.2,h⟩⟩ : Σ t,chartGood p T t)=⟨u,⟨v,hv⟩⟩ := by subst w; rfl
        exact mk _ (rhs u v) _ }
  rw [size,Nat.card_congr eqv,Nat.card_sigma]

private lemma solveOne {p r : ℕ} (hp : p.Prime) (A B C c : ℕ)
    (hu : ¬ p ∣ A) (hb : p ∣ B) (hc : p ∣ C) :
    ∃! z : Fin (p^r), (c+A*z.val+B*z.val^2+C*z.val^3) % (p^r)=0 := by
  let m := p^r; let oneDimNZ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f (x : ZMod m) := (c:ZMod m)+A*x+B*x^2+C*x^3
  have inj : Function.Injective f := by
    intro x y e; let n := A+B*(x.val+y.val)+C*(x.val^2+x.val*y.val+y.val^2)
    have ne : ¬p∣n := by
      have hD : p∣B*(x.val+y.val)+C*(x.val^2+x.val*y.val+y.val^2) :=
        dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hc _)
      change ¬p∣A+B*(x.val+y.val)+C*(x.val^2+x.val*y.val+y.val^2)
      rw [Nat.add_assoc]; exact fun h ↦ hu ((Nat.dvd_add_iff_left hD).mpr h)
    have un : IsUnit (n:ZMod m) :=
      (ZMod.isUnit_iff_coprime ..).mpr ((hp.coprime_iff_not_dvd.mpr ne).symm.pow_right _)
    apply sub_eq_zero.mp; apply un.mul_left_cancel; rw [mul_zero]
    dsimp only [f] at e; dsimp only [n]; push_cast; simp only [ZMod.natCast_zmod_val]
    linear_combination e
  let z := (Equiv.ofBijective f ((Finite.injective_iff_bijective ..).mp inj)).symm 0
  have ez : f z=0 := (Equiv.ofBijective f _).apply_symm_apply 0
  have test (v : Fin m) : (c+A*v.val+B*v.val^2+C*v.val^3)%m=0 ↔ f v.val=0 := by
    rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff]; push_cast; rfl
  refine ⟨⟨z.val,ZMod.val_lt _⟩,(test _).mpr (by simpa only [ZMod.natCast_zmod_val] using ez),?_⟩
  intro w hw; apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt w.isLt] using
    congrArg ZMod.val (inj (((test _).mp hw).trans ez.symm))

-- For a fixed residue in one coordinate there are exactly S lifts to modulus m*S.
private lemma chosenCard (m S : ℕ) (hm : 0 < m) (P : ℕ → Prop)
    (per : ∀ x, P x ↔ P (x % m)) (ex : ∃! x : Fin m, P x.val) :
    Nat.card {v : Fin (m*S) // P v.val}=S := by
  classical
  obtain ⟨w,hw,un⟩ := ex
  let f (j : Fin S) : {v : Fin (m*S) // P v.val} :=
    ⟨⟨w.val+m*j.val,by nlinarith [Nat.mul_le_mul_left m j.isLt,w.isLt]⟩,
     (per _).mpr (by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w.isLt] using hw)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e; apply Fin.ext
      have eq := congrArg (fun t : {v : Fin (m*S) // P v.val} ↦ t.val.val) e
      change w.val+m*i.val=w.val+m*j.val at eq
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel eq)
    · rintro ⟨v,hv⟩; let j : Fin S := ⟨v.val/m,Nat.div_lt_of_lt_mul (by simp)⟩
      have eq := congrArg Fin.val (un ⟨v.val%m,Nat.mod_lt _ hm⟩ ((per v.val).mp hv))
      refine ⟨j,Subtype.ext (Fin.ext ?_)⟩; dsimp only [j,f]
      rw [← eq]; exact Nat.mod_add_div ..
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fin]

-- Choose three coordinates freely; the remaining polynomial permutes its residue ring.
private lemma activeCard (p r S : ℕ) (u : Vec (p ^ 2)) (hp : p.Prime)
    (hs : S ∣ p) (h0 : prim p (fun i ↦ (u i).val))
    (hc : p ^ 2 * S ∣ valF (fun i ↦ (u i).val)) (hgrad : ∀ i, S ∣ grad (fun i ↦ (u i).val) i)
    (i : Fin 4) (pivot : ¬ p ∣ linear S (fun j ↦ (u j).val) i) :
    Nat.card (chartGood p (p^r*S) u)=(p^r*S)^3*S := by
  classical
  let z (i : Fin 4) := (u i).val; let T := p^r*S; let m := p^r
  have pm : ∀ v : Vec T, prim p (chart p T u v) ↔ prim p z := by
    intro v; unfold prim; apply exists_congr; intro j
    simp only [chart,z,pow_two,mul_assoc,Nat.add_mul_mod_self_left]
  have fact (v : Vec T) : good p (p^2*T) (chart p T u v) ↔ Q p S z (fun j ↦ (v j).val)%m=0 := by
    rw [good,pm,and_iff_right h0,← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero]
    have e := expand p z (fun j ↦ (v j).val) S hs hgrad
    change _∣valF (fun j ↦ z j+p^2*(v j).val) ↔ _
    rw [e,show p^2*T=(p^2*S)*m by dsimp [T,m]; ring]
    conv_lhs => rhs; arg 1; rw [← Nat.mul_div_cancel' hc]
    rw [← Nat.mul_add]
    exact Nat.mul_dvd_mul_iff_left (mul_pos (pow_pos hp.pos _) (Nat.pos_of_dvd_of_pos hs hp.pos))
  let rem (v : chartGood p T u) : Fin 3 → Fin T := i.removeNth v.val
  have fiber (w : Fin 3 → Fin T) : Nat.card {v : chartGood p T u // rem v=w}=S := by
    let other := i.insertNth (α:=fun _ ↦ ℕ) (0:ℕ) (fun j ↦ (w j).val)
    let constTerm := Q p S z other
    let A := linear S z i; let B := quad p S z i; let C := cub p S i
    let cond (n : ℕ) := (constTerm+A*n+B*n^2+C*n^3)%m=0
    have expr (n : ℕ) : Q p S z (i.insertNth (α:=fun _ ↦ ℕ) n fun j ↦ (w j).val) =
        constTerm+A*n+B*n^2+C*n^3 := by
      dsimp only [Q,constTerm,other,A,B,C]
      rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]; ring
    have iso : {v : chartGood p T u // rem v=w} ≃ {n : Fin T // cond n.val} :=
      { toFun := fun v ↦ ⟨v.val.val i,by
          have ok := (fact _).mp v.val.property; change _%m=0
          rw [← expr]; convert ok using 2; apply congrArg (Q p S z)
          funext j; refine Fin.succAboveCases i ?_ ?_ j
          · simp
          · intro k; have := congrFun v.property k
            simpa [rem,Fin.removeNth] using congrArg Fin.val this.symm⟩
        invFun := fun n ↦ ⟨⟨i.insertNth n.val w,(fact _).mpr (by
          have H := n.property; dsimp only [cond] at H; rw [← expr] at H
          convert H using 2; apply congrArg (Q p S z); funext j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp
          · intro q; simp)⟩,by simp [rem]⟩
        left_inv := fun v ↦ by
          apply Subtype.ext; apply Subtype.ext
          change i.insertNth (v.val.val i) w = v.val.val
          calc i.insertNth (v.val.val i) w = i.insertNth (v.val.val i) (i.removeNth v.val.val) :=
                 congrArg (fun t : Fin 3 → Fin T ↦
                   i.insertNth (α:=fun _ ↦ Fin T) (v.val.val i) t) v.property.symm
               _ = _ := Fin.insertNth_self_removeNth i v.val.val
        right_inv := fun v ↦ by apply Subtype.ext; simp }
    have pd : p ∣ p^2/S := by
      rw [pow_two,Nat.mul_div_assoc _ hs]; exact dvd_mul_right ..
    have pd4 : p ∣ p^4/S := by
      rw [show p^4=p^2*p^2 by ring,
        Nat.mul_div_assoc _ (hs.trans (dvd_pow_self _ (by decide : 2≠0)))]
      exact pd.trans (dvd_mul_left ..)
    have ex := solveOne (r:=r) hp A B C constTerm pivot (dvd_mul_of_dvd_right pd _)
      (dvd_mul_of_dvd_right pd4 _)
    rw [Nat.card_congr iso]; apply chosenCard m S (pow_pos hp.pos _) cond _ ex
    intro n; dsimp only [cond]
    have e : n ≡ n%m [MOD m] := (Nat.mod_modEq ..).symm
    exact (Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.refl _) (e.mul_left A))
      ((e.pow 2).mul_left B)) ((e.pow 3).mul_left C)).congr_left
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv rem).symm,Nat.card_sigma]
  simp only [fiber,Finset.sum_const,card_univ,nsmul_eq_mul]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]; rfl

private def validCenter (p : ℕ) (u : Fin 4 → ℕ) :=
  ∃ i, linear (shift p u) u i % p ≠ 0
private lemma allCounts (p k : ℕ) (hp : p.Prime)
    (valid : ∀ u : Vec (p^2), wt p (fun i ↦ (u i).val) ≠ 0 → validCenter p (fun i ↦ (u i).val)) :
    size p (p^(k+3))=p^(3*(k+1)) * ∑ u : Vec (p^2),wt p (fun i ↦ (u i).val) := by
  classical
  let T := p^(k+1)
  have de : p^(k+3)=p^2*T := by dsimp [T]; ring
  rw [de,decompose,Finset.mul_sum]; apply sum_congr rfl; intro u _
  let z (i : Fin 4) := (u i).val; let S := shift p z
  have choice : S=p ∨ S=1 := by dsimp [S,shift]; split_ifs <;> simp
  have sd : S∣p := choice.elim (fun e ↦ e ▸ dvd_rfl) (fun e ↦ e ▸ one_dvd p)
  have gd (i) : S ∣ grad z i := by
    dsimp only [S,shift]; split_ifs with h
    · exact Nat.dvd_iff_mod_eq_zero.mpr (h i)
    · exact one_dvd _
  change Nat.card (chartGood p T u)=p^(3*(k+1))*wt p z
  by_cases good : prim p z ∧ valF z%(p^2*S)=0
  · have w : wt p z=S := ite_eq_left good
    have nz : 0<S := Nat.pos_of_dvd_of_pos sd hp.pos
    obtain ⟨i,hi⟩ := valid u (w.trans_ne nz.ne')
    have pr := (Nat.dvd_iff_mod_eq_zero.not).mpr hi
    have H := activeCard p k S u hp sd good.1 (Nat.dvd_iff_mod_eq_zero.mpr good.2) gd i pr
    rcases choice with e|e
    · have eq : T=p^k*S := by rw [e]; exact pow_succ _ _
      rw [eq,H,w]; rw [← eq]; dsimp only [T]; ring
    · have eq : T=p^(k+1)*S := by rw [e,mul_one]
      have H := activeCard p (k+1) S u hp sd good.1 (Nat.dvd_iff_mod_eq_zero.mpr good.2) gd i pr
      rw [eq,H,w,← eq]; dsimp only [T]; ring
  · rw [show wt p z=0 from ite_eq_right good,mul_zero,Nat.card_eq_zero]
    left; constructor; rintro ⟨v,hv⟩; apply good
    have hprim (j) : chart p T u v j%p=z j%p := by
      simp only [chart,z,pow_two,mul_assoc,Nat.add_mul_mod_self_left]
    have h1 := hv.1; unfold prim at h1; simp_rw [hprim] at h1
    refine ⟨h1,Nat.dvd_iff_mod_eq_zero.mp ?_⟩
    have div : p^2*S∣p^2*T := Nat.mul_dvd_mul_left _ (sd.trans (dvd_pow_self _ (by omega : k+1≠0)))
    have h2 := div.trans (Nat.dvd_iff_mod_eq_zero.mpr hv.2)
    change p^2*S ∣ valF (fun i ↦ z i + p^2*(v i).val) at h2
    rw [expand _ _ _ _ sd gd] at h2
    exact (Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr h2

private def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n+f n
private lemma tally_eq (n : ℕ) (f : ℕ → ℕ) : tally f n=∑ i : Fin n,f i.val := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Fin.sum_univ_castSucc]; rfl
private def grid (m : ℕ) (g : (Fin 4 → ℕ) → ℕ) :=
  tally (fun w ↦ tally (fun x ↦ tally (fun y ↦ tally (fun z ↦ g ![w,x,y,z]) m) m) m) m
private lemma grid_eq (m : ℕ) (g : (Fin 4 → ℕ) → ℕ) :
    grid m g = ∑ x : Vec m,g (fun i ↦ (x i).val) := by
  let e (j : ℕ) := Fin.consEquiv (fun _ : Fin (j+1) ↦ Fin m)
  have sum (j : ℕ) (f : (Fin (j+1) → Fin m) → ℕ) : (∑ v,f v)=∑ i,∑ w,f (Fin.cons i w) := by
    rw [← (e j).sum_comp f,Fintype.sum_prod_type]; rfl
  unfold grid; simp_rw [tally_eq]; rw [sum 3,sum_congr rfl (fun i _ ↦ sum 2 _)]
  simp_rw [sum 1,sum 0]; simp only [Fintype.sum_unique]; congr!; rename_i j; fin_cases j <;> rfl
private def countTest (p m : ℕ) (x : Fin 4 → ℕ) := if prim p x ∧ valF x%m=0 then 1 else 0
private lemma smallSize (p m : ℕ) : size p m=grid m (countTest p m) := by
  classical
  rw [grid_eq,size,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold countTest
  convert (Finset.sum_boole (fun u : Vec m ↦ good p m (fun i ↦ (u i).val)) univ).symm using 2
  congr!
private def exceptionTest (p : ℕ) (x : Fin 4 → ℕ) :=
  if wt p x≠0 ∧ (∀ i,linear (shift p x) x i%p=0) then 1 else 0
private lemma validate (p : ℕ) (h : grid (p ^ 2) (exceptionTest p) = 0) (u : Vec (p ^ 2)) :
    wt p (fun i ↦ (u i).val) ≠ 0 → validCenter p (fun i ↦ (u i).val) := by
  rw [grid_eq,Finset.sum_eq_zero_iff] at h
  intro w; by_contra hv; unfold validCenter at hv; push Not at hv
  have := h u (Finset.mem_univ u); simp only [exceptionTest,ite_eq_right_iff] at this
  exact (by simpa [exceptionTest,w,hv] using h u (Finset.mem_univ u) : False)

private lemma sumForm {R : Type*} [CommRing R] (v : Fin 4 → R) :
    bremnerForm v=∑ j,(a j:R)*v j^3 := by simp [a,bremnerForm,Fin.sum_univ_succ]; ring
-- Away from the coefficient primes, every nonzero modular solution has a unit derivative.
private lemma goodLocal (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    ∃ v : Fin 4 → ℤ_[p], v≠0 ∧ bremnerForm v=0 := by
  classical
  let f : MvPolynomial (Fin 4) (ZMod p) := ∑ i, MvPolynomial.C (a i:ZMod p)*MvPolynomial.X i^3
  have deg : f.totalDegree < Fintype.card (Fin 4) := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le ?_)
      (by decide : 3 < Fintype.card (Fin 4))
    intro i _; exact (MvPolynomial.totalDegree_mul ..).trans (by
      simp only [MvPolynomial.totalDegree_C,zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp))
  let Sol0 := {x : Fin 4 → ZMod p // MvPolynomial.eval x f=0}
  have dv := char_dvd_card_solutions p deg
  have ev (x : Fin 4 → ZMod p) : MvPolynomial.eval x f=bremnerForm x := by simp [f,sumForm]
  have zero : bremnerForm (0:Fin 4→ZMod p)=0 := by simp [bremnerForm]
  obtain ⟨x,non,eq⟩ : ∃ x : Fin 4 → ZMod p, x≠0 ∧ bremnerForm x=0 := by
    by_contra! H
    let point : Sol0 := ⟨0,(ev _).trans zero⟩
    have all (z : Sol0) : z=point :=
      Subtype.ext (by by_contra h; exact H _ h ((ev _).symm.trans z.2))
    have one := Fintype.card_eq_one_iff.mpr ⟨point,all⟩
    exact hp.out.not_dvd_one (one ▸ dv)
  obtain ⟨i,hi⟩ : ∃ j,x j ≠ 0 := by by_contra! H; apply non; funext j; exact H j
  let u (j : Fin 4) := (x j).val
  let W : ℕ := ∑ j∈univ.erase i, a j*(u j)^3
  have A0 : (a i:ZMod p)≠0 := by
    have np (q : ℕ) (hq : q.Prime) (ne : p≠q) : ¬p∣q :=
      fun d ↦ ((Nat.dvd_prime hq).mp d).elim hp.out.ne_one ne
    have nt := np 2 Nat.prime_two h2; have nr := np 3 Nat.prime_three h3
    have nf := np 5 (by decide) h5
    apply (ZMod.natCast_eq_zero_iff ..).not.mpr
    fin_cases i
    · exact nf
    · change ¬p ∣ 3*3; rw [hp.out.dvd_mul]; tauto
    · change ¬p ∣ 2*5; rw [hp.out.dvd_mul]; tauto
    · change ¬p ∣ 2*(2*3); simp only [hp.out.dvd_mul]; tauto
  have cunit : ¬p ∣ 3*a i*(u i)^2 := by
    have hd : ¬p∣3 := fun d ↦ ((Nat.dvd_prime Nat.prime_three).mp d).elim hp.out.ne_one h3
    have hx : ¬p∣u i := (ZMod.natCast_eq_zero_iff ..).not.mp (by simpa [u] using hi)
    intro d; rcases hp.out.dvd_mul.mp d with v|v
    · exact (hp.out.dvd_mul.mp v).elim hd ((ZMod.natCast_eq_zero_iff ..).not.mp A0)
    · exact hx (hp.out.dvd_of_dvd_pow v)
  have div : p∣a i*(u i)^3+W := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    change ((a i*(u i)^3+∑ j∈univ.erase i,a j*(u j)^3:ℕ):ZMod p)=0
    push_cast; simp only [u,ZMod.natCast_zmod_val]
    rw [Finset.add_sum_erase univ (fun j ↦ (a j:ZMod p)*(x j)^3) (mem_univ i),← sumForm,eq]
  let poly : Polynomial ℤ := Polynomial.C (a i:ℤ)*Polynomial.X^3+Polynomial.C (W:ℤ)
  let start : ℤ_[p] := (u i:ℕ)
  have fval : poly.aeval start = ((a i*(u i)^3+W:ℕ):ℤ_[p]) := by simp [poly,start]
  have der : poly.derivative.aeval start=((3*a i*(u i)^2:ℕ):ℤ_[p]) := by
    simp [poly,start,map_ofNat]; ring
  have un := PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cunit)
  have lt : ‖poly.aeval start‖<‖poly.derivative.aeval start‖^2 := by
    rw [fval,der,un,one_pow]; exact PadicInt.norm_natCast_lt_one_iff.mpr div
  obtain ⟨z,hz,dist,_,_⟩ := hensels_lemma lt
  let v := Function.update (fun j ↦ ((u j:ℕ):ℤ_[p])) i z
  refine ⟨v,?_,?_⟩
  · intro e; have h := congrFun e i; change v i=0 at h; simp only [v,Function.update_self] at h
    rw [h,zero_sub,norm_neg,der,un] at dist
    exact ((ZMod.natCast_eq_zero_iff ..).not.mp (by simpa [u] using hi))
      (PadicInt.norm_natCast_lt_one_iff.mp dist)
  · rw [sumForm,← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [v,Function.update_self]
    simp only [poly,Polynomial.aeval_add,Polynomial.aeval_mul,Polynomial.aeval_X,
      Polynomial.aeval_C,map_pow] at hz
    convert hz using 1; dsimp only [W]; push_cast; congr 1
    apply sum_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
private lemma bad3 : ∃ v : Fin 4 → ℤ_[3], v≠0 ∧ bremnerForm v=0 := by
  let f : Polynomial ℤ := Polynomial.C 5*Polynomial.X^3-95
  have eq : f.aeval (-2:ℤ_[3])=(-135:ℤ) := by norm_num [f, map_ofNat]
  have der : f.derivative.aeval (-2:ℤ_[3])=(60:ℤ) := by norm_num [f, map_ofNat]
  have lo : ‖(-135:ℤ_[3])‖≤(3:ℝ)^(-(3:ℕ):ℤ) := (PadicInt.norm_int_le_pow_iff_dvd ..).mpr (by decide)
  have up : ‖(60:ℤ_[3])‖ = (3:ℝ)⁻¹ := by
    rw [show (60:ℤ_[3])=3*20 by ring,norm_mul,
      show ‖(3:ℤ_[3])‖=(3:ℝ)⁻¹ from PadicInt.norm_p (p:=3),
      show ‖(20:ℤ_[3])‖=1 from PadicInt.norm_natCast_eq_one_iff.mpr (by decide),mul_one]
  obtain ⟨z,hz,_,_,_⟩ := hensels_lemma (F:=f) (a:=(-2:ℤ_[3])) (by
    rw [eq,der]; norm_cast; rw [up]; norm_num at lo ⊢; linarith)
  refine ⟨![z,-1,1,-2],fun h ↦ one_ne_zero (congrFun h 2),?_⟩
  have he : 5 * z^3 - 95 = 0 := by simpa [f,map_ofNat] using hz
  change 5*z^3+9*(-1)^3+10*1^3+12*(-2)^3=0; linear_combination he
private lemma simpleBad (p : ℕ) [_bremnerPrime : Fact p.Prime] (c w h : ℕ) (dv : p ∣ c * w ^ 3 + h)
    (unit : p.Coprime (3 * c * w ^ 2)) (B : Fin 4 → ℤ_[p] → ℤ_[p])
    (i : Fin 4) (test : ∀ z, bremnerForm (fun j ↦ B j z) = c * z ^ 3 + h)
    (non : ∀ z, B i z ≠ 0) : ∃ v : Fin 4 → ℤ_[p], v ≠ 0 ∧ bremnerForm v = 0 := by
  let f : Polynomial ℤ := Polynomial.C (c:ℤ)*Polynomial.X^3+Polynomial.C (h:ℤ)
  have fe : f.aeval (w:ℤ_[p])=((c*w^3+h:ℕ):ℤ_[p]) := by simp [f]
  have der : f.derivative.aeval (w:ℤ_[p])=((3*c*w^2:ℕ):ℤ_[p]) := by simp [f,map_ofNat]; ring
  obtain ⟨z,hz,_,_,_⟩ := hensels_lemma (F:=f) (a:=(w:ℤ_[p])) (by
    rw [fe,der,PadicInt.norm_natCast_eq_one_iff.mpr unit,one_pow]
    exact PadicInt.norm_natCast_lt_one_iff.mpr dv)
  refine ⟨fun j ↦ B j z,fun H ↦ non z (congrFun H i),?_⟩; rw [test]; simpa [f] using hz

private def row (m w : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  tally (fun x ↦ tally (fun y ↦ tally (fun z ↦ f w x y z) m) m) m
private def cells (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) := tally (fun w ↦ row m w f) m
private lemma cells_eq (m : ℕ) (g : (Fin 4 → ℕ) → ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (e : ∀ w x y z, g ![w, x, y, z] = f w x y z) : grid m g = cells m f := by
  dsimp only [grid,cells,row]; simp_rw [e]
private def countFast (p m w x y z : ℕ) :=
  if (w%p≠0 ∨ x%p≠0 ∨ y%p≠0 ∨ z%p≠0) ∧ (5*w^3+9*x^3+10*y^3+12*z^3)%m=0 then 1 else 0
private def stage (p w x y z : ℕ) :=
  if 15*w^2%p=0 ∧ 27*x^2%p=0 ∧ 30*y^2%p=0 ∧ 36*z^2%p=0 then p else 1
private def wFast (p w x y z : ℕ) :=
  let S := stage p w x y z
  if countFast p (p^2*S) w x y z=1 then S else 0
private def exFast (p w x y z : ℕ) :=
  let S := stage p w x y z
  if wFast p w x y z≠0 ∧ (15*w^2/S)%p=0 ∧ (27*x^2/S)%p=0 ∧
    (30*y^2/S)%p=0 ∧ (36*z^2/S)%p=0 then 1 else 0
private lemma fEq (w x y z : ℕ) : valF ![w,x,y,z]=5*w^3+9*x^3+10*y^3+12*z^3 := by
  simp [valF,Fin.sum_univ_succ,a]; ring
private lemma stageEq (p w x y z : ℕ) : shift p ![w,x,y,z]=stage p w x y z := by
  simp [shift,stage,Fin.forall_fin_succ,grad,a]
private lemma countEq (p m w x y z : ℕ) : countTest p m ![w,x,y,z]=countFast p m w x y z := by
  simp [countTest,countFast,prim,Fin.exists_fin_succ,fEq]
private lemma wtEq (p w x y z : ℕ) : wt p ![w,x,y,z]=wFast p w x y z := by
  simp [wt,wFast,countFast,prim,fEq,stageEq,Fin.exists_fin_succ]
private lemma exEq (p w x y z : ℕ) : exceptionTest p ![w,x,y,z]=exFast p w x y z := by
  simp [exceptionTest,exFast,wtEq,linear,stageEq,Fin.forall_fin_succ,grad,a]

private lemma early2 : cells 2 (countFast 2 2) = 7 := by
  decide +kernel

private lemma base2 : cells 4 (countFast 2 4) = 48 := by
  decide +kernel

private lemma weights2 : cells 4 (wFast 2) = 32 := by
  decide +kernel

private lemma exceptional2 : cells 4 (exFast 2) = 0 := by
  decide +kernel

private lemma early3 : cells 3 (countFast 3 3) = 26 := by
  decide +kernel

private lemma base3 : cells 9 (countFast 3 9) = 648 := by
  decide +kernel

private lemma weights3 : cells 9 (wFast 3) = 486 := by
  decide +kernel

private lemma exceptional3 : cells 9 (exFast 3) = 0 := by
  decide +kernel

private lemma early5 : cells 5 (countFast 5 5) = 124 := by
  decide +kernel

-- Splitting the modulus-25 sums by their first coordinate keeps kernel checks independent.
private lemma base5Row0 : row 25 0 (countFast 5 25) = 500 := by decide +kernel
private lemma base5Row1 : row 25 1 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row2 : row 25 2 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row3 : row 25 3 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row4 : row 25 4 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row5 : row 25 5 (countFast 5 25) = 500 := by decide +kernel
private lemma base5Row6 : row 25 6 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row7 : row 25 7 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row8 : row 25 8 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row9 : row 25 9 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row10 : row 25 10 (countFast 5 25) = 500 := by decide +kernel
private lemma base5Row11 : row 25 11 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row12 : row 25 12 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row13 : row 25 13 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row14 : row 25 14 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row15 : row 25 15 (countFast 5 25) = 500 := by decide +kernel
private lemma base5Row16 : row 25 16 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row17 : row 25 17 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row18 : row 25 18 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row19 : row 25 19 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row20 : row 25 20 (countFast 5 25) = 500 := by decide +kernel
private lemma base5Row21 : row 25 21 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row22 : row 25 22 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row23 : row 25 23 (countFast 5 25) = 625 := by decide +kernel
private lemma base5Row24 : row 25 24 (countFast 5 25) = 625 := by decide +kernel
private lemma base5 : cells 25 (countFast 5 25) = 15000 := by
  dsimp only [cells]; simp only [tally,
    base5Row0, base5Row1, base5Row2, base5Row3,
    base5Row4, base5Row5, base5Row6, base5Row7,
    base5Row8, base5Row9, base5Row10, base5Row11,
    base5Row12, base5Row13, base5Row14, base5Row15,
    base5Row16, base5Row17, base5Row18, base5Row19,
    base5Row20, base5Row21, base5Row22, base5Row23,
    base5Row24]

private lemma weights5Row0 : row 25 0 (wFast 5) = 500 := by decide +kernel
private lemma weights5Row1 : row 25 1 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row2 : row 25 2 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row3 : row 25 3 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row4 : row 25 4 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row5 : row 25 5 (wFast 5) = 500 := by decide +kernel
private lemma weights5Row6 : row 25 6 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row7 : row 25 7 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row8 : row 25 8 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row9 : row 25 9 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row10 : row 25 10 (wFast 5) = 500 := by decide +kernel
private lemma weights5Row11 : row 25 11 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row12 : row 25 12 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row13 : row 25 13 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row14 : row 25 14 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row15 : row 25 15 (wFast 5) = 500 := by decide +kernel
private lemma weights5Row16 : row 25 16 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row17 : row 25 17 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row18 : row 25 18 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row19 : row 25 19 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row20 : row 25 20 (wFast 5) = 500 := by decide +kernel
private lemma weights5Row21 : row 25 21 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row22 : row 25 22 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row23 : row 25 23 (wFast 5) = 625 := by decide +kernel
private lemma weights5Row24 : row 25 24 (wFast 5) = 625 := by decide +kernel
private lemma weights5 : cells 25 (wFast 5) = 15000 := by
  dsimp only [cells]; simp only [tally,
    weights5Row0, weights5Row1, weights5Row2, weights5Row3,
    weights5Row4, weights5Row5, weights5Row6, weights5Row7,
    weights5Row8, weights5Row9, weights5Row10, weights5Row11,
    weights5Row12, weights5Row13, weights5Row14, weights5Row15,
    weights5Row16, weights5Row17, weights5Row18, weights5Row19,
    weights5Row20, weights5Row21, weights5Row22, weights5Row23,
    weights5Row24]

private lemma exceptional5Row0 : row 25 0 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row1 : row 25 1 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row2 : row 25 2 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row3 : row 25 3 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row4 : row 25 4 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row5 : row 25 5 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row6 : row 25 6 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row7 : row 25 7 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row8 : row 25 8 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row9 : row 25 9 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row10 : row 25 10 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row11 : row 25 11 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row12 : row 25 12 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row13 : row 25 13 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row14 : row 25 14 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row15 : row 25 15 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row16 : row 25 16 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row17 : row 25 17 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row18 : row 25 18 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row19 : row 25 19 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row20 : row 25 20 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row21 : row 25 21 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row22 : row 25 22 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row23 : row 25 23 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5Row24 : row 25 24 (exFast 5) = 0 := by decide +kernel
private lemma exceptional5 : cells 25 (exFast 5) = 0 := by
  dsimp only [cells]; simp only [tally,
    exceptional5Row0, exceptional5Row1, exceptional5Row2, exceptional5Row3,
    exceptional5Row4, exceptional5Row5, exceptional5Row6, exceptional5Row7,
    exceptional5Row8, exceptional5Row9, exceptional5Row10, exceptional5Row11,
    exceptional5Row12, exceptional5Row13, exceptional5Row14, exceptional5Row15,
    exceptional5Row16, exceptional5Row17, exceptional5Row18, exceptional5Row19,
    exceptional5Row20, exceptional5Row21, exceptional5Row22, exceptional5Row23,
    exceptional5Row24]

/-- The number of solutions modulo $p^k$ with some chosen coordinate representative nonzero modulo
$p$ (equivalently a unit modulo $p^k$ when $p$ is prime and $k\ge1$). -/
public def bremnerPrimitiveCount (p k : ℕ) :=
  Nat.card {x : Fin 4 → Fin (p^k) // (∃ i, (x i).val%p≠0) ∧
    bremnerForm (fun i ↦ ((x i).val : ZMod (p^k)))=0}
private lemma actual (p k : ℕ) : bremnerPrimitiveCount p k = size p (p^k) := by
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro x
  rw [← castF, ZMod.natCast_eq_zero_iff]; exact and_congr_right (fun _ ↦ Nat.dvd_iff_mod_eq_zero)
private lemma sizes (p : ℕ) (u : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5) :
    size p (p^(u+3)) = p^(3*(u+1))*(if p=2 then 32 else if p=3 then 486 else 15000) := by
  have hp : p.Prime := by rcases h with rfl|rfl|rfl <;> decide
  have comp : (∑ x : Vec (p^2),wt p (fun i ↦ (x i).val)) = cells (p^2) (wFast p) :=
    (grid_eq _ _).symm.trans (cells_eq _ _ _ (wtEq p))
  apply (allCounts p u hp (validate p ?_)).trans
  · rw [comp]; rcases h with rfl|rfl|rfl
    · exact congrArg (fun x ↦ 2^(3*(u+1))*x) weights2
    · exact congrArg (fun x ↦ 3^(3*(u+1))*x) weights3
    · exact congrArg (fun x ↦ 5^(3*(u+1))*x) weights5
  · rw [cells_eq _ _ _ (exEq p)]; rcases h with rfl|rfl|rfl
    · exact exceptional2
    · exact exceptional3
    · exact exceptional5
private lemma baseCount (p k : ℕ) (m : ℕ) (e : p ^ k = m) :
    bremnerPrimitiveCount p k = cells m (countFast p m) := by
  rw [actual,e,smallSize,cells_eq _ _ _ (countEq p m)]

/-- **Primitive solutions of Bremner's cubic at two, three and five.**
The cubic $5x^3+9y^3+10z^3+12w^3=0$ has a nonzero integral point
over every p-adic field. Count ordered solutions modulo each prime power with at least one unit
coordinate. After the initial levels, successive counts grow by the cube of the prime. Dividing
by the modulus cubed gives exactly one half, two thirds and twenty-four twenty-fifths. These are
counts before quotienting by scalar multiplication.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction* (2018), Chapter 18, §4,
Theorem 18.9(b), p. 232 (not read; unverified).
The local existence statement is attributed there to Bremner. The primitive counts are derived;
the global obstruction is not needed. -/
public theorem bremner_cubic_bad_prime_fibers :
    (∀ (p : ℕ) [_bremnerPrime : Fact p.Prime], ∃ x : Fin 4 → ℤ_[p], x ≠ 0 ∧ bremnerForm x = 0) ∧
    bremnerPrimitiveCount 2 1 = 7 ∧ bremnerPrimitiveCount 2 2 = 48 ∧
    bremnerPrimitiveCount 3 1 = 26 ∧ bremnerPrimitiveCount 3 2 = 648 ∧
    bremnerPrimitiveCount 5 1 = 124 ∧
    (∀ k ≥ 3, bremnerPrimitiveCount 2 k = 2 ^ (3 * k - 1) ∧
      bremnerPrimitiveCount 3 k = 2 * 3 ^ (3 * k - 1)) ∧
    (∀ k ≥ 2, bremnerPrimitiveCount 5 k = 24 * 5 ^ (3 * k - 2)) := by
  refine ⟨?_,(baseCount 2 1 2 rfl).trans early2,(baseCount 2 2 4 rfl).trans base2,
    (baseCount 3 1 3 rfl).trans early3,(baseCount 3 2 9 rfl).trans base3,
    (baseCount 5 1 5 rfl).trans early5,?_,?_⟩
  · intro p hp; by_cases h2 : p=2
    · subst p; exact simpleBad 2 5 1 9 (by decide) (by decide)
        (fun i z ↦ ![z,1,0,0] i) 1 (fun z ↦ by simp [bremnerForm]) (fun z ↦ one_ne_zero)
    by_cases h3 : p=3
    · subst p; exact bad3
    by_cases h5 : p=5
    · subst p; exact simpleBad 5 12 2 9 (by decide) (by decide)
        (fun i z ↦ ![0,1,0,z] i) 1 (fun z ↦ by simp [bremnerForm]; ring) (fun z ↦ one_ne_zero)
    exact goodLocal p h2 h3 h5
  · rintro k hk; obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 3 u,actual,actual,sizes 2 u (Or.inl rfl),sizes 3 u (Or.inr (Or.inl rfl))]
    norm_num only [ite_true,ite_false,↓reduceIte]
    rw [show 3*(u+3)-1=3*(u+1)+5 by omega,pow_add,pow_add]; constructor <;> ring
  · rintro k hk; rcases eq_or_lt_of_le hk with e|le
    · subst k; exact (baseCount 5 2 25 rfl).trans base5
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 3≤k by omega); rw [e,Nat.add_comm 3 u]
    rw [actual,sizes 5 u (Or.inr (Or.inr rfl)),show 3*(u+3)-2=3*(u+1)+4 by omega,pow_add]
    norm_num; ring

end
end MetaMathlibExt
