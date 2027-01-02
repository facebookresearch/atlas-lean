/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MinusThreeTwenty
open Matrix
public abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)
public abbrev GroupAt (n : ℕ) := (Mat n)ˣ
private def mat (n a b c d : ℕ) : Mat n := !![a,b;c,d]
private def unit {n : ℕ} (x y : Mat n) (e : x * y = 1 ∧ y * x = 1) : GroupAt n := ⟨x, y, e.1, e.2⟩
private def grp {G : Type*} [Group G] {m : ℕ} (a : Fin m → G) := Subgroup.closure (Set.range a)
private def word {G : Type*} [Group G] {m : ℕ} (gs : Fin m → G) (w : List (Fin m)) :=
    (w.map gs).prod
private lemma wordMem {G : Type*} [Group G] {m : ℕ} (gs : Fin m → G) (w : List
    (Fin m)) : word gs w∈grp gs := by
  induction w with
  | nil => exact (grp gs).one_mem
  | cons i w h => exact (grp gs).mul_mem (Subgroup.subset_closure ⟨i,rfl⟩) h
private lemma stage {G D : Type*} [Group G] [Finite G] [Group D] {m n t : ℕ} [NeZero t]
    (a : Fin m → G) (b : Fin n → G) (rep : Fin t → G) (π : G →* D)
    (bw : Fin n → List (Fin m)) (B : ∀ i, b i = word a (bw i))
    (tw : Fin t → List (Fin m)) (T : ∀ i, rep i = word a (tw i))
    (next : Fin t → Fin m → Fin t) (carry : Fin t → Fin m → List (Fin n))
    (step : ∀ i j, rep i * a j = word b (carry i j) * rep (next i j))
    (zero : rep 0 = 1) (ki : ∀ i, π (b i) = 1) (distinct : ∀ i j, π (rep i) = π (rep j) → i = j) :
    Nat.card (grp a)=Nat.card (grp b)*t := by
  have sub : grp b≤grp a := by
    apply (Subgroup.closure_le (grp a)).mpr; rintro _ ⟨i,rfl⟩
    exact (B i).symm ▸ wordMem a (bw i)
  have tr (i : Fin t) : rep i∈grp a := (T i).symm ▸ wordMem a (tw i)
  have ker : grp b≤π.ker := by apply (Subgroup.closure_le π.ker).mpr; rintro _ ⟨i,rfl⟩; exact ki i
  let f (z : grp b × Fin t) : grp a := ⟨z.1.val*rep z.2,(grp a).mul_mem (sub z.1.prop) (tr _)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h; have e : x.val*rep i=y.val*rep j := congrArg Subtype.val h
    have d := congrArg π e; have hx : π x.val=1 := ker x.prop; have hy : π y.val=1 := ker y.prop
    rw [map_mul,map_mul,hx,hy,one_mul,one_mul] at d; obtain rfl := distinct _ _ d
    exact Prod.ext (Subtype.ext (mul_right_cancel e)) rfl
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have h : x∈Submonoid.closure (Set.range a) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range a) ▸ hx
    suffices k : ∃ y : grp b,∃ i : Fin t,x=y.val*rep i by
      obtain ⟨y,i,eq⟩ := k; exact ⟨(y,i),Subtype.ext eq.symm⟩
    clear hx
    induction h using Submonoid.closure_induction_right with
    | one => exact ⟨1,0,by simp [zero]⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨k,i,rfl⟩ := ih
      exact ⟨⟨k.val*word b (carry i j),(grp b).mul_mem k.prop (wordMem b (carry i j))⟩,next i j,
        by
          change (k.val*rep i)*a j=(k.val*word b (carry i j))*rep (next i j)
          rw [mul_assoc,step,←mul_assoc]⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod,Nat.card_fin]
private lemma emp {G : Type*} [Group G] (a : Fin 0 → G) : Nat.card (grp a) = 1 := by
  have e : grp a=⊥ := by simp [grp,Set.range_eq_empty]
  rw [e]; simp
private def reduce {n d : ℕ} (h : d ∣ n) : GroupAt n →* GroupAt d :=
  Units.map ((ZMod.castHom h (ZMod d)).mapMatrix (m:=Fin 2)).toMonoidHom

private def eLift {n : ℕ} [NeZero n] (b : ZMod 2) (c : ZMod n) : ZMod (n*2) :=
    ((b.val+2*c.val:ℕ):ZMod (n*2))
private def hi {n : ℕ} [NeZero n] (x : ZMod (n * 2)) : ZMod n := (x.val / 2:ℕ)
private def lo (n : ℕ) : ZMod (n*2)→+*ZMod 2 := ZMod.castHom (dvd_mul_left _ _) _
private lemma loVal {n : ℕ} [NeZero n] (x : ZMod (n * 2)) : lo n x = (x.val:ZMod 2) := by
  rw [←map_natCast (lo n) x.val,ZMod.natCast_zmod_val]
private lemma bits {n : ℕ} [NeZero n] (b : ZMod 2) (c : ZMod n) : lo n (eLift b c)=b ∧ hi
    (eLift b c)=c := by
  have hb := b.val_lt; have hc := c.val_lt; have lt : b.val+2*c.val<n*2 := by omega
  constructor
  · unfold eLift; rw [map_natCast]; push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val]
  · unfold hi eLift
    rw [ZMod.val_natCast_of_lt lt,show (b.val+2*c.val)/2=c.val by omega,ZMod.natCast_zmod_val]
private lemma join {n : ℕ} [NeZero n] (a : ZMod (n * 2)) : eLift (lo n a) (hi a) = a := by
  have lt := a.val_lt; have l : a.val/2<n := by omega
  unfold eLift hi
  rw [loVal,ZMod.val_natCast,ZMod.val_natCast_of_lt l,Nat.mod_add_div,ZMod.natCast_zmod_val]
private lemma ambient2 (k : ℕ) : Nat.card (GroupAt (2^k*2))=6*(2^k)^4 := by
  let n := 2^k; have nz : NeZero n := ⟨pow_ne_zero _ (by decide)⟩
  let lower := reduce (n:=n*2) (d:=2) (dvd_mul_left _ _)
  let raised (b : GroupAt 2) (c : Mat n) : Mat (n*2) := fun i j => eLift (b.val i j) (c i j)
  have low (b : GroupAt 2) (c : Mat n) : (raised b c).map (lo n)=b.val := by
    ext i j; exact (bits ..).1
  have invert (b : GroupAt 2) (c : Mat n) : IsUnit (raised b c) := by
    rw [Matrix.isUnit_iff_isUnit_det]; let x := (raised b c).det
    have good : lo n x≠0 := by
      have q := (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
      have q' : (lo n) x=b.val.det := by rw [←low b c]; exact (RingHom.map_det ..)
      rw [q']; exact isUnit_iff_ne_zero.mp q
    have nd : ¬2∣x.val := fun d => good ((loVal x).trans ((ZMod.natCast_eq_zero_iff ..).mpr d))
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.pow_right (k+1)
    change IsUnit x; rw [←ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime ..).mpr (by simpa only [pow_succ] using cop)
  let e : (GroupAt 2 × Mat n) ≃ GroupAt (n*2) := {
    toFun := fun ⟨b,c⟩ => (invert b c).unit
    invFun := fun a => (lower a,fun i j => hi (a.val i j))
    left_inv := by
      rintro ⟨b,c⟩; apply Prod.ext
      · apply Units.ext; ext i j; change lo n ((invert b c).unit.val i j)=_
        rw [IsUnit.unit_spec]; exact (bits ..).1
      · ext i j; change hi ((invert b c).unit.val i j)=_; rw [IsUnit.unit_spec]; exact (bits ..).2
    right_inv := by intro a; apply Units.ext; ext i j; rw [IsUnit.unit_spec]; exact join _ }
  have small : Nat.card (GroupAt 2)=6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [←Nat.card_congr e,Nat.card_prod,small,Nat.card_eq_fintype_card (α:=Mat n)]
  change 6*Fintype.card (Fin 2→Fin 2→ZMod n)=6*n^4
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul]

public abbrev V2 (n : ℕ) := ZMod n × ZMod n
private def act {n : ℕ} (v : V2 n) (M : GroupAt n) : V2 n :=
  (v.1*M.val 0 0+v.2*M.val 1 0,v.1*M.val 0 1+v.2*M.val 1 1)
private lemma actOne {n : ℕ} (v : V2 n) : act v 1=v := by ext <;> simp [act]
private lemma actMul {n : ℕ} (v : V2 n) (M N : GroupAt n) : act v (M*N)=act (act v M) N := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
/-- The orbit of a torsion coordinate pair under the right action. -/
public def orbit {n : ℕ} (H : Subgroup (GroupAt n)) (v : V2 n) := Set.range (fun a : H => act
    v a.val)
private lemma orbitCert {n m t : ℕ} [NeZero n] [NeZero t] (gs : Fin m → GroupAt n)
    (v : Fin t → V2 n) (w : Fin t → List (Fin m)) (next : Fin t → Fin m → Fin t)
    (reach : ∀ i, act (v 0) (word gs (w i)) = v i) (step : ∀ i j, act (v i) (gs j) = v (next i j)) :
    orbit (grp gs) (v 0)=Set.range v := by
  ext x; constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩; change ∃ i,v i=act (v 0) a
    have mem : a∈Submonoid.closure (Set.range gs) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range gs) ▸ ha
    clear ha; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,(actOne _).symm⟩
    | mul_right a _ b h ih => obtain ⟨j,rfl⟩ := h; obtain ⟨i,e⟩ := ih
                              exact ⟨next i j,by rw [actMul,←e,step]⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨word gs (w i),wordMem gs _⟩,reach i⟩
/-- At least one coordinate is odd. For n = 2^k with k ≥ 1 this is equivalent to exact additive
order n. -/
public abbrev primitive {n : ℕ} [NeZero n] (v : V2 n) := v.1.val%2=1 ∨ v.2.val%2=1
public abbrev Entries := ℕ × ℕ × ℕ × ℕ
private def readMat (n : ℕ) (a : Entries) := mat n a.1 a.2.1 a.2.2.1 a.2.2.2
/-- The subgroup generated by the specified invertible matrices at the finite modulus n. -/
public def generated (n : ℕ) (spec : List Entries) : Subgroup (GroupAt n) :=
  Subgroup.closure {u | u.val ∈ spec.map (readMat n)}
private lemma bridge {n m : ℕ} (spec : List Entries) (gs : Fin m → GroupAt n)
    (h : List.ofFn (fun i => (gs i).val) = spec.map (readMat n)) : grp gs = generated n spec := by
  unfold grp generated; congr 1; ext u; rw [←h]
  simp only [List.mem_ofFn,Set.mem_ofPred_eq,Set.mem_range]
  exact ⟨fun ⟨i,e⟩ => ⟨i,congrArg Units.val e⟩,fun ⟨i,e⟩ => ⟨i,Units.ext e⟩⟩
private lemma subgroup_in {G : Type*} [Group G] {m n : ℕ} (gs : Fin m → G) (ks : Fin n → G)
    (w : Fin n → List (Fin m)) (h : ∀ i, ks i = word gs (w i)) : grp ks ≤ grp gs := by
  apply (Subgroup.closure_le _).mpr; rintro _ ⟨i,rfl⟩; exact (h i).symm ▸ wordMem gs (w i)
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def mainG : List Entries :=
  [(11, 4, 8, 3), (15, 11, 0, 1), (7, 2, 2, 1), (15, 15, 1, 0)]
private def mainGL2M0 : GroupAt 2 :=
  unit (mat 2 1 0 0 1) (mat 2 1 0 0 1) (by decide +kernel)
private def mainGL2M1 : GroupAt 2 :=
  unit (mat 2 1 1 0 1) (mat 2 1 1 0 1) (by decide +kernel)
private def mainGL2M2 : GroupAt 2 :=
  unit (mat 2 1 1 1 0) (mat 2 0 1 1 1) (by decide +kernel)
private def mainGL2S0 : Fin 4 → GroupAt 2 :=
  ![mainGL2M0, mainGL2M1, mainGL2M0, mainGL2M2]
private def mainGL2S1 : Fin 0 → GroupAt 2 := Fin.elim0
private lemma mainGL2S1Size : Nat.card (grp mainGL2S1)=1 := emp _
private def mainGL2M3 : GroupAt 2 :=
  unit (mat 2 0 1 1 0) (mat 2 0 1 1 0) (by decide +kernel)
private def mainGL2M4 : GroupAt 2 :=
  unit (mat 2 1 0 1 1) (mat 2 1 0 1 1) (by decide +kernel)
private def mainGL2M5 : GroupAt 2 :=
  unit (mat 2 0 1 1 1) (mat 2 1 1 1 0) (by decide +kernel)
private def mainGL2S0R : Fin 6 → GroupAt 2 :=
  ![mainGL2M0, mainGL2M1, mainGL2M2, mainGL2M3, mainGL2M4, mainGL2M5]
private def mainGL2S0B : Fin 0 → List (Fin 4) :=
  Fin.elim0
private def mainGL2S0T : Fin 6 → List (Fin 4) :=
  ![[], [1], [3], [1, 3], [3, 1], [3, 3]]
private def mainGL2S0N : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 1, 0, 2], ![1, 0, 1, 3], ![2, 4, 2, 5], ![3, 5, 3, 4], ![4, 2, 4, 1], ![5, 3, 5, 0]]
private def mainGL2S0C : Fin 6 → Fin 4 → List (Fin 0) :=
  ![![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [],
    []], ![[], [], [], []]]
private lemma mainGL2S0Size : Nat.card (grp mainGL2S0)=6 := by
  have h := stage mainGL2S0 mainGL2S1 mainGL2S0R (reduce (n:=2) (d:=2) (by decide))
    mainGL2S0B (by decide +kernel) mainGL2S0T (by decide +kernel)
    mainGL2S0N mainGL2S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL2S1Size] at h; exact h
private lemma mainGL2Bridge : grp mainGL2S0=generated 2 mainG := bridge mainG mainGL2S0
    (by decide +kernel)
private lemma mainGL2Size : Nat.card (generated 2 mainG)=6 := mainGL2Bridge ▸ mainGL2S0Size
private lemma mainGL2Index : (generated 2 mainG).index=1 := by
  have h := (generated 2 mainG).index_mul_card; rw [mainGL2Size] at h
  have a : Nat.card (GroupAt 2)=6 := ambient2 0
  rw [a] at h; omega
private def mainGL2O0VPart0 : Array (V2 2) :=
  #[(0, 1), (1, 0), (1, 1)]
private def mainGL2O0V (i : Fin 3) : V2 2 :=
  (mainGL2O0VPart0).getD (i.val%12) (0, 0)

private def mainGL2O0WPart0 : Array (List (Fin 4)) :=
  #[[], [3], [3, 1]]
private def mainGL2O0W (i : Fin 3) : List (Fin 4) :=
  (mainGL2O0WPart0).getD (i.val%12) []

private def mainGL2O0NPart0 : Array (Fin 4 → Fin 3) :=
  #[![0, 0, 0, 1], ![1, 2, 1, 2], ![2, 1, 2, 0]]
private def mainGL2O0N (i : Fin 3) : Fin 4 → Fin 3 :=
  (mainGL2O0NPart0).getD (i.val%12) (fun _ => 0)

private def mainGL2TagAtPart0 : Array (ℕ) :=
  #[3, 0, 1, 2]
private def mainGL2TagAt (i : Fin 4) : ℕ :=
  (mainGL2TagAtPart0).getD (i.val%12) 3

private def mainGL2Tag (v : V2 2) : ℕ :=
  mainGL2TagAt ⟨v.1.val*2+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma mainGL2O0Data : orbit (grp mainGL2S0) (0, 1)=
    {v | 0≤mainGL2Tag v ∧ mainGL2Tag v<3} ∧ Nat.card (orbit (grp mainGL2S0) (0, 1))=3 := by
  have eq := orbitCert mainGL2S0 mainGL2O0V mainGL2O0W mainGL2O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp mainGL2S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 3,mainGL2Tag (mainGL2O0V i)=0+i.val := by decide +kernel
  have incl : Set.range mainGL2O0V ⊆ {v | 0≤mainGL2Tag v ∧ mainGL2Tag v<3} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ mainGL2Tag _ ∧ mainGL2Tag _ < _; rw [back]; omega
  have inj : Function.Injective mainGL2O0V := by
    intro i j h; apply Fin.ext; have z := congrArg mainGL2Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range mainGL2O0V = {v | 0≤mainGL2Tag v ∧ mainGL2Tag v<3} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma mainGL2Orbit : (∀ v : V2 2,primitive v ↔ v∈orbit (grp mainGL2S0) (0, 1)) ∧
    Nat.card (orbit (grp mainGL2S0) (0, 1))=3 := by
  refine ⟨?_, mainGL2O0Data.2⟩
  intro v; rw [mainGL2O0Data.1]
  exact (by decide +kernel : ∀ x : V2 2,primitive x ↔ (0≤mainGL2Tag x ∧ mainGL2Tag x<3)) v
private def mainGL4M0 : GroupAt 4 :=
  unit (mat 4 3 0 0 3) (mat 4 3 0 0 3) (by decide +kernel)
private def mainGL4M1 : GroupAt 4 :=
  unit (mat 4 3 3 0 1) (mat 4 3 3 0 1) (by decide +kernel)
private def mainGL4M2 : GroupAt 4 :=
  unit (mat 4 3 2 2 1) (mat 4 3 2 2 1) (by decide +kernel)
private def mainGL4M3 : GroupAt 4 :=
  unit (mat 4 3 3 1 0) (mat 4 0 1 3 3) (by decide +kernel)
private def mainGL4S0 : Fin 4 → GroupAt 4 :=
  ![mainGL4M0, mainGL4M1, mainGL4M2, mainGL4M3]
private def mainGL4S1 : Fin 2 → GroupAt 4 :=
  ![mainGL4M0, mainGL4M2]
private def mainGL4S2 : Fin 0 → GroupAt 4 := Fin.elim0
private lemma mainGL4S2Size : Nat.card (grp mainGL4S2)=1 := emp _
private def mainGL4M4 : GroupAt 4 :=
  unit (mat 4 1 0 0 1) (mat 4 1 0 0 1) (by decide +kernel)
private def mainGL4M5 : GroupAt 4 :=
  unit (mat 4 1 2 2 3) (mat 4 1 2 2 3) (by decide +kernel)
private def mainGL4S1R : Fin 4 → GroupAt 4 :=
  ![mainGL4M4, mainGL4M0, mainGL4M2, mainGL4M5]
private def mainGL4S1B : Fin 0 → List (Fin 2) :=
  Fin.elim0
private def mainGL4S1T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def mainGL4S1N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def mainGL4S1C : Fin 4 → Fin 2 → List (Fin 0) :=
  ![![[], []], ![[], []], ![[], []], ![[], []]]
private lemma mainGL4S1Size : Nat.card (grp mainGL4S1)=4 := by
  have h := stage mainGL4S1 mainGL4S2 mainGL4S1R (reduce (n:=4) (d:=4) (by decide))
    mainGL4S1B (by decide +kernel) mainGL4S1T (by decide +kernel)
    mainGL4S1N mainGL4S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL4S2Size] at h; exact h
private def mainGL4M6 : GroupAt 4 :=
  unit (mat 4 0 1 1 0) (mat 4 0 1 1 0) (by decide +kernel)
private def mainGL4M7 : GroupAt 4 :=
  unit (mat 4 1 0 3 3) (mat 4 1 0 3 3) (by decide +kernel)
private def mainGL4M8 : GroupAt 4 :=
  unit (mat 4 0 1 3 3) (mat 4 3 3 1 0) (by decide +kernel)
private def mainGL4S0R : Fin 6 → GroupAt 4 :=
  ![mainGL4M4, mainGL4M1, mainGL4M3, mainGL4M6, mainGL4M7, mainGL4M8]
private def mainGL4S0B : Fin 2 → List (Fin 4) :=
  ![[0], [2]]
private def mainGL4S0T : Fin 6 → List (Fin 4) :=
  ![[], [1], [3], [1, 3], [3, 1], [3, 3]]
private def mainGL4S0N : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 1, 0, 2], ![1, 0, 1, 3], ![2, 4, 2, 5], ![3, 5, 3, 4], ![4, 2, 4, 1], ![5, 3, 5, 0]]
private def mainGL4S0C : Fin 6 → Fin 4 → List (Fin 2) :=
  ![![[0], [], [1], []], ![[0], [], [0, 1], []], ![[0], [], [1], []], ![[0], [], [0, 1], []],
    ![[0], [], [0, 1], []], ![[0], [], [1], []]]
private lemma mainGL4S0Size : Nat.card (grp mainGL4S0)=24 := by
  have h := stage mainGL4S0 mainGL4S1 mainGL4S0R (reduce (n:=4) (d:=2) (by decide))
    mainGL4S0B (by decide +kernel) mainGL4S0T (by decide +kernel)
    mainGL4S0N mainGL4S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL4S1Size] at h; exact h
private lemma mainGL4Bridge : grp mainGL4S0=generated 4 mainG := bridge mainG mainGL4S0
    (by decide +kernel)
private lemma mainGL4Size : Nat.card (generated 4 mainG)=24 := mainGL4Bridge ▸ mainGL4S0Size
private lemma mainGL4Index : (generated 4 mainG).index=4 := by
  have h := (generated 4 mainG).index_mul_card; rw [mainGL4Size] at h
  have a : Nat.card (GroupAt 4)=96 := ambient2 1
  rw [a] at h; omega
private def mainGL4O0VPart0 : Array (V2 4) :=
  #[(0, 1), (0, 3), (2, 1), (1, 0), (2, 3), (3, 0), (3, 2), (3, 3), (1, 2), (1, 1), (1, 3), (3,
    1)]
private def mainGL4O0V (i : Fin 12) : V2 4 :=
  (mainGL4O0VPart0).getD (i.val%12) (0, 0)

private def mainGL4O0WPart0 : Array (List (Fin 4)) :=
  #[[], [0], [2], [3], [0, 2], [0, 3], [2, 3], [3, 1], [0, 2, 3], [0, 3, 1], [2, 3, 1], [2, 3,
    3]]
private def mainGL4O0W (i : Fin 12) : List (Fin 4) :=
  (mainGL4O0WPart0).getD (i.val%12) []

private def mainGL4O0NPart0 : Array (Fin 4 → Fin 12) :=
  #[![1, 0, 2, 3], ![0, 1, 4, 5], ![4, 4, 0, 6], ![5, 7, 6, 7], ![2, 2, 1, 8], ![3, 9, 8, 9],
    ![8, 10, 3, 11], ![9, 3, 11, 0], ![6, 11, 5, 10], ![7, 5, 10, 1], ![11, 6, 9, 4], ![10, 8,
    7, 2]]
private def mainGL4O0N (i : Fin 12) : Fin 4 → Fin 12 :=
  (mainGL4O0NPart0).getD (i.val%12) (fun _ => 0)

private def mainGL4TagAtPart0 : Array (ℕ) :=
  #[12, 0, 12, 1, 3, 9, 8, 10, 12, 2, 12, 4]
private def mainGL4TagAtPart1 : Array (ℕ) :=
  #[5, 11, 6, 7]
private def mainGL4TagAt (i : Fin 16) : ℕ :=
  ((if i.val < 12 then mainGL4TagAtPart0 else mainGL4TagAtPart1)).getD (i.val%12) 12

private def mainGL4Tag (v : V2 4) : ℕ :=
  mainGL4TagAt ⟨v.1.val*4+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma mainGL4O0Data : orbit (grp mainGL4S0) (0, 1)=
    {v | 0≤mainGL4Tag v ∧ mainGL4Tag v<12} ∧ Nat.card (orbit (grp mainGL4S0) (0, 1))=12 := by
  have eq := orbitCert mainGL4S0 mainGL4O0V mainGL4O0W mainGL4O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp mainGL4S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 12,mainGL4Tag (mainGL4O0V i)=0+i.val := by decide +kernel
  have incl : Set.range mainGL4O0V ⊆ {v | 0≤mainGL4Tag v ∧ mainGL4Tag v<12} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ mainGL4Tag _ ∧ mainGL4Tag _ < _; rw [back]; omega
  have inj : Function.Injective mainGL4O0V := by
    intro i j h; apply Fin.ext; have z := congrArg mainGL4Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range mainGL4O0V = {v | 0≤mainGL4Tag v ∧ mainGL4Tag v<12} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma mainGL4Orbit : (∀ v : V2 4,primitive v ↔ v∈orbit (grp mainGL4S0) (0, 1)) ∧
    Nat.card (orbit (grp mainGL4S0) (0, 1))=12 := by
  refine ⟨?_, mainGL4O0Data.2⟩
  intro v; rw [mainGL4O0Data.1]
  exact (by decide +kernel : ∀ x : V2 4,primitive x ↔ (0≤mainGL4Tag x ∧ mainGL4Tag x<12)) v
private def mainGL8M0 : GroupAt 8 :=
  unit (mat 8 3 4 0 3) (mat 8 3 4 0 3) (by decide +kernel)
private def mainGL8M1 : GroupAt 8 :=
  unit (mat 8 7 3 0 1) (mat 8 7 3 0 1) (by decide +kernel)
private def mainGL8M2 : GroupAt 8 :=
  unit (mat 8 7 2 2 1) (mat 8 3 2 2 5) (by decide +kernel)
private def mainGL8M3 : GroupAt 8 :=
  unit (mat 8 7 7 1 0) (mat 8 0 1 7 7) (by decide +kernel)
private def mainGL8S0 : Fin 4 → GroupAt 8 :=
  ![mainGL8M0, mainGL8M1, mainGL8M2, mainGL8M3]
private def mainGL8M4 : GroupAt 8 :=
  unit (mat 8 1 6 6 7) (mat 8 5 6 6 3) (by decide +kernel)
private def mainGL8M5 : GroupAt 8 :=
  unit (mat 8 1 4 4 1) (mat 8 1 4 4 1) (by decide +kernel)
private def mainGL8S1 : Fin 4 → GroupAt 8 :=
  ![mainGL8M0, mainGL8M2, mainGL8M4, mainGL8M5]
private def mainGL8M6 : GroupAt 8 :=
  unit (mat 8 5 0 0 5) (mat 8 5 0 0 5) (by decide +kernel)
private def mainGL8M7 : GroupAt 8 :=
  unit (mat 8 1 4 0 1) (mat 8 1 4 0 1) (by decide +kernel)
private def mainGL8S2 : Fin 3 → GroupAt 8 :=
  ![mainGL8M5, mainGL8M6, mainGL8M7]
private def mainGL8S3 : Fin 0 → GroupAt 8 := Fin.elim0
private lemma mainGL8S3Size : Nat.card (grp mainGL8S3)=1 := emp _
private def mainGL8M8 : GroupAt 8 :=
  unit (mat 8 1 0 0 1) (mat 8 1 0 0 1) (by decide +kernel)
private def mainGL8M9 : GroupAt 8 :=
  unit (mat 8 5 4 4 5) (mat 8 5 4 4 5) (by decide +kernel)
private def mainGL8M10 : GroupAt 8 :=
  unit (mat 8 1 0 4 1) (mat 8 1 0 4 1) (by decide +kernel)
private def mainGL8M11 : GroupAt 8 :=
  unit (mat 8 5 4 0 5) (mat 8 5 4 0 5) (by decide +kernel)
private def mainGL8M12 : GroupAt 8 :=
  unit (mat 8 5 0 4 5) (mat 8 5 0 4 5) (by decide +kernel)
private def mainGL8S2R : Fin 8 → GroupAt 8 :=
  ![mainGL8M8, mainGL8M5, mainGL8M6, mainGL8M7, mainGL8M9, mainGL8M10, mainGL8M11, mainGL8M12]
private def mainGL8S2B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def mainGL8S2T : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def mainGL8S2N : Fin 8 → Fin 3 → Fin 8 :=
  ![![1, 2, 3], ![0, 4, 5], ![4, 0, 6], ![5, 6, 0], ![2, 1, 7], ![3, 7, 1], ![7, 3, 2], ![6, 5,
    4]]
private def mainGL8S2C : Fin 8 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []],
    ![[], [], []], ![[], [], []]]
private lemma mainGL8S2Size : Nat.card (grp mainGL8S2)=8 := by
  have h := stage mainGL8S2 mainGL8S3 mainGL8S2R (reduce (n:=8) (d:=8) (by decide))
    mainGL8S2B (by decide +kernel) mainGL8S2T (by decide +kernel)
    mainGL8S2N mainGL8S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL8S3Size] at h; exact h
private def mainGL8S1R : Fin 4 → GroupAt 8 :=
  ![mainGL8M8, mainGL8M0, mainGL8M2, mainGL8M4]
private def mainGL8S1B : Fin 3 → List (Fin 4) :=
  ![[3], [1, 1], [0, 1, 2]]
private def mainGL8S1T : Fin 4 → List (Fin 4) :=
  ![[], [0], [1], [2]]
private def mainGL8S1N : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 2, 3, 0], ![0, 3, 2, 1], ![3, 0, 1, 2], ![2, 1, 0, 3]]
private def mainGL8S1C : Fin 4 → Fin 4 → List (Fin 3) :=
  ![![[], [], [], [0]], ![[], [1, 2], [1, 2], [0]], ![[1, 2], [1], [2], [0]], ![[1, 2], [2],
    [1], [0]]]
private lemma mainGL8S1Size : Nat.card (grp mainGL8S1)=32 := by
  have h := stage mainGL8S1 mainGL8S2 mainGL8S1R (reduce (n:=8) (d:=4) (by decide))
    mainGL8S1B (by decide +kernel) mainGL8S1T (by decide +kernel)
    mainGL8S1N mainGL8S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL8S2Size] at h; exact h
private def mainGL8M13 : GroupAt 8 :=
  unit (mat 8 4 1 1 0) (mat 8 0 1 1 4) (by decide +kernel)
private def mainGL8M14 : GroupAt 8 :=
  unit (mat 8 1 4 7 3) (mat 8 5 4 7 7) (by decide +kernel)
private def mainGL8M15 : GroupAt 8 :=
  unit (mat 8 0 1 7 7) (mat 8 7 7 1 0) (by decide +kernel)
private def mainGL8S0R : Fin 6 → GroupAt 8 :=
  ![mainGL8M8, mainGL8M1, mainGL8M3, mainGL8M13, mainGL8M14, mainGL8M15]
private def mainGL8S0B : Fin 4 → List (Fin 4) :=
  ![[0], [2], [1, 2, 1], [1, 3, 1, 3]]
private def mainGL8S0T : Fin 6 → List (Fin 4) :=
  ![[], [1], [3], [1, 3], [3, 1], [3, 3]]
private def mainGL8S0N : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 1, 0, 2], ![1, 0, 1, 3], ![2, 4, 2, 5], ![3, 5, 3, 4], ![4, 2, 4, 1], ![5, 3, 5, 0]]
private def mainGL8S0C : Fin 6 → Fin 4 → List (Fin 4) :=
  ![![[0], [], [1], []], ![[0], [], [2], []], ![[1, 1, 1, 2, 3], [], [0, 2, 3], []], ![[0, 3],
    [3], [2, 3], [0, 1, 1, 1, 2, 3]], ![[1, 1, 1, 2, 3], [], [0, 1, 3], [0, 1, 1, 1, 2, 3]],
    ![[0, 3], [3], [1, 3], []]]
private lemma mainGL8S0Size : Nat.card (grp mainGL8S0)=192 := by
  have h := stage mainGL8S0 mainGL8S1 mainGL8S0R (reduce (n:=8) (d:=2) (by decide))
    mainGL8S0B (by decide +kernel) mainGL8S0T (by decide +kernel)
    mainGL8S0N mainGL8S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL8S1Size] at h; exact h
private lemma mainGL8Bridge : grp mainGL8S0=generated 8 mainG := bridge mainG mainGL8S0
    (by decide +kernel)
private lemma mainGL8Size : Nat.card (generated 8 mainG)=192 := mainGL8Bridge ▸ mainGL8S0Size
private lemma mainGL8Index : (generated 8 mainG).index=8 := by
  have h := (generated 8 mainG).index_mul_card; rw [mainGL8Size] at h
  have a : Nat.card (GroupAt 8)=1536 := ambient2 2
  rw [a] at h; omega
private def mainGL8O0VPart0 : Array (V2 8) :=
  #[(0, 1), (0, 3), (2, 1), (1, 0), (6, 3), (3, 0), (6, 7), (0, 5), (7, 6), (3, 4), (7, 3), (7,
    2)]
private def mainGL8O0VPart1 : Array (V2 8) :=
  #[(7, 7), (2, 5), (0, 7), (5, 2), (1, 4), (5, 1), (5, 6), (5, 5), (1, 2), (5, 0), (1, 3), (5,
    4)]
private def mainGL8O0VPart2 : Array (V2 8) :=
  #[(7, 1), (1, 5), (4, 1), (1, 7), (3, 1), (7, 5), (3, 6), (7, 0), (7, 4), (5, 3), (3, 7), (4,
    3)]
private def mainGL8O0VPart3 : Array (V2 8) :=
  #[(3, 5), (5, 7), (3, 2), (3, 3), (2, 7), (1, 6), (4, 7), (4, 5), (6, 1), (6, 5), (1, 1), (2,
    3)]
private def mainGL8O0V (i : Fin 48) : V2 8 :=
  ((if i.val < 24 then (if i.val < 12 then mainGL8O0VPart0 else mainGL8O0VPart1) else (if i.val
    < 36 then mainGL8O0VPart2 else mainGL8O0VPart3))).getD (i.val%12) (0, 0)

private def mainGL8O0WPart0 : Array (List (Fin 4)) :=
  #[[], [0], [2], [3], [0, 2], [0, 3], [2, 1], [2, 2], [2, 3], [3, 0], [3, 1], [3, 2]]
private def mainGL8O0WPart1 : Array (List (Fin 4)) :=
  #[[3, 3], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [2, 1,
    3], [2, 2, 3], [2, 3, 1], [2, 3, 2]]
private def mainGL8O0WPart2 : Array (List (Fin 4)) :=
  #[[2, 3, 3], [3, 0, 3], [3, 1, 3], [3, 2, 1], [3, 2, 3], [3, 3, 2], [0, 2, 1, 3], [0, 2, 2,
    3], [0, 2, 3, 2], [0, 2, 3, 3], [0, 3, 0, 3], [0, 3, 1, 3]]
private def mainGL8O0WPart3 : Array (List (Fin 4)) :=
  #[[0, 3, 2, 1], [0, 3, 3, 2], [2, 1, 3, 0], [2, 2, 3, 3], [2, 3, 1, 3], [2, 3, 3, 1], [3, 0,
    3, 3], [3, 1, 3, 1], [3, 1, 3, 2], [3, 2, 3, 3], [0, 2, 2, 3, 3], [0, 3, 1, 3, 2]]
private def mainGL8O0W (i : Fin 48) : List (Fin 4) :=
  ((if i.val < 24 then (if i.val < 12 then mainGL8O0WPart0 else mainGL8O0WPart1) else (if i.val
    < 36 then mainGL8O0WPart2 else mainGL8O0WPart3))).getD (i.val%12) []

private def mainGL8O0NPart0 : Array (Fin 4 → Fin 48) :=
  #[![1, 0, 2, 3], ![0, 1, 4, 5], ![4, 6, 7, 8], ![9, 10, 11, 12], ![2, 13, 14, 15], ![16, 17,
    18, 19], ![13, 2, 1, 20], ![14, 7, 13, 21], ![18, 22, 23, 24], ![3, 19, 15, 25], ![19, 3,
    24, 26], ![15, 27, 21, 28]]
private def mainGL8O0NPart1 : Array (Fin 4 → Fin 48) :=
  #[![17, 16, 29, 0], ![6, 4, 0, 30], ![7, 14, 6, 31], ![11, 28, 32, 33], ![5, 12, 8, 34],
    ![12, 5, 33, 35], ![8, 36, 31, 22], ![10, 9, 37, 1], ![38, 29, 9, 27], ![32, 34, 38, 39],
    ![36, 8, 19, 40], ![31, 39, 30, 10]]
private def mainGL8O0NPart2 : Array (Fin 4 → Fin 48) :=
  #[![37, 41, 34, 2], ![39, 31, 27, 42], ![35, 43, 44, 23], ![28, 11, 17, 6], ![27, 15, 12,
    45], ![33, 20, 39, 44], ![41, 37, 16, 36], ![23, 25, 41, 46], ![21, 46, 20, 17], ![29, 38,
    25, 4], ![46, 21, 36, 43], ![26, 42, 47, 32]]
private def mainGL8O0NPart3 : Array (Fin 4 → Fin 48) :=
  #[![22, 18, 10, 13], ![24, 30, 46, 47], ![20, 33, 3, 29], ![25, 23, 28, 7], ![45, 45, 35,
    18], ![30, 24, 5, 37], ![43, 35, 40, 9], ![42, 26, 45, 16], ![47, 47, 43, 38], ![40, 40,
    26, 11], ![34, 32, 22, 14], ![44, 44, 42, 41]]
private def mainGL8O0N (i : Fin 48) : Fin 4 → Fin 48 :=
  ((if i.val < 24 then (if i.val < 12 then mainGL8O0NPart0 else mainGL8O0NPart1) else (if i.val
    < 36 then mainGL8O0NPart2 else mainGL8O0NPart3))).getD (i.val%12) (fun _ => 0)

private def mainGL8TagAtPart0 : Array (ℕ) :=
  #[48, 0, 48, 1, 48, 7, 48, 14, 3, 46, 20, 22]
private def mainGL8TagAtPart1 : Array (ℕ) :=
  #[16, 25, 41, 27, 48, 2, 48, 47, 48, 13, 48, 40]
private def mainGL8TagAtPart2 : Array (ℕ) :=
  #[5, 28, 38, 39, 9, 36, 30, 34, 48, 26, 48, 35]
private def mainGL8TagAtPart3 : Array (ℕ) :=
  #[48, 43, 48, 42, 21, 17, 15, 33, 23, 19, 18, 37]
private def mainGL8TagAtPart4 : Array (ℕ) :=
  #[48, 44, 48, 4, 48, 45, 48, 6, 31, 24, 11, 10]
private def mainGL8TagAtPart5 : Array (ℕ) :=
  #[32, 29, 8, 12]
private def mainGL8TagAt (i : Fin 64) : ℕ :=
  ((if i.val < 36 then (if i.val < 12 then mainGL8TagAtPart0 else (if i.val < 24 then
    mainGL8TagAtPart1 else mainGL8TagAtPart2)) else (if i.val < 48 then mainGL8TagAtPart3 else
    (if i.val < 60 then mainGL8TagAtPart4 else mainGL8TagAtPart5)))).getD (i.val%12) 48

private def mainGL8Tag (v : V2 8) : ℕ :=
  mainGL8TagAt ⟨v.1.val*8+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma mainGL8O0Data : orbit (grp mainGL8S0) (0, 1)=
    {v | 0≤mainGL8Tag v ∧ mainGL8Tag v<48} ∧ Nat.card (orbit (grp mainGL8S0) (0, 1))=48 := by
  have eq := orbitCert mainGL8S0 mainGL8O0V mainGL8O0W mainGL8O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp mainGL8S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 48,mainGL8Tag (mainGL8O0V i)=0+i.val := by decide +kernel
  have incl : Set.range mainGL8O0V ⊆ {v | 0≤mainGL8Tag v ∧ mainGL8Tag v<48} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ mainGL8Tag _ ∧ mainGL8Tag _ < _; rw [back]; omega
  have inj : Function.Injective mainGL8O0V := by
    intro i j h; apply Fin.ext; have z := congrArg mainGL8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range mainGL8O0V = {v | 0≤mainGL8Tag v ∧ mainGL8Tag v<48} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma mainGL8Orbit : (∀ v : V2 8,primitive v ↔ v∈orbit (grp mainGL8S0) (0, 1)) ∧
    Nat.card (orbit (grp mainGL8S0) (0, 1))=48 := by
  refine ⟨?_, mainGL8O0Data.2⟩
  intro v; rw [mainGL8O0Data.1]
  exact (by decide +kernel : ∀ x : V2 8,primitive x ↔ (0≤mainGL8Tag x ∧ mainGL8Tag x<48)) v
private def mainGL16M0 : GroupAt 16 :=
  unit (mat 16 11 4 8 3) (mat 16 3 12 8 11) (by decide +kernel)
private def mainGL16M1 : GroupAt 16 :=
  unit (mat 16 15 11 0 1) (mat 16 15 11 0 1) (by decide +kernel)
private def mainGL16M2 : GroupAt 16 :=
  unit (mat 16 7 2 2 1) (mat 16 11 10 10 13) (by decide +kernel)
private def mainGL16M3 : GroupAt 16 :=
  unit (mat 16 15 15 1 0) (mat 16 0 1 15 15) (by decide +kernel)
private def mainGL16S0 : Fin 4 → GroupAt 16 :=
  ![mainGL16M0, mainGL16M1, mainGL16M2, mainGL16M3]
private def mainGL16M4 : GroupAt 16 :=
  unit (mat 16 1 14 14 7) (mat 16 13 6 6 11) (by decide +kernel)
private def mainGL16M5 : GroupAt 16 :=
  unit (mat 16 1 12 12 1) (mat 16 1 4 4 1) (by decide +kernel)
private def mainGL16S1 : Fin 4 → GroupAt 16 :=
  ![mainGL16M0, mainGL16M2, mainGL16M4, mainGL16M5]
private def mainGL16M6 : GroupAt 16 :=
  unit (mat 16 9 8 0 9) (mat 16 9 8 0 9) (by decide +kernel)
private def mainGL16M7 : GroupAt 16 :=
  unit (mat 16 5 0 0 5) (mat 16 13 0 0 13) (by decide +kernel)
private def mainGL16M8 : GroupAt 16 :=
  unit (mat 16 1 12 8 9) (mat 16 1 4 8 9) (by decide +kernel)
private def mainGL16S2 : Fin 4 → GroupAt 16 :=
  ![mainGL16M5, mainGL16M6, mainGL16M7, mainGL16M8]
private def mainGL16M9 : GroupAt 16 :=
  unit (mat 16 1 8 8 1) (mat 16 1 8 8 1) (by decide +kernel)
private def mainGL16M10 : GroupAt 16 :=
  unit (mat 16 9 0 0 9) (mat 16 9 0 0 9) (by decide +kernel)
private def mainGL16S3 : Fin 3 → GroupAt 16 :=
  ![mainGL16M6, mainGL16M9, mainGL16M10]
private def mainGL16S4 : Fin 0 → GroupAt 16 := Fin.elim0
private lemma mainGL16S4Size : Nat.card (grp mainGL16S4)=1 := emp _
private def mainGL16M11 : GroupAt 16 :=
  unit (mat 16 1 0 0 1) (mat 16 1 0 0 1) (by decide +kernel)
private def mainGL16M12 : GroupAt 16 :=
  unit (mat 16 9 0 8 9) (mat 16 9 0 8 9) (by decide +kernel)
private def mainGL16M13 : GroupAt 16 :=
  unit (mat 16 1 8 0 1) (mat 16 1 8 0 1) (by decide +kernel)
private def mainGL16M14 : GroupAt 16 :=
  unit (mat 16 9 8 8 9) (mat 16 9 8 8 9) (by decide +kernel)
private def mainGL16M15 : GroupAt 16 :=
  unit (mat 16 1 0 8 1) (mat 16 1 0 8 1) (by decide +kernel)
private def mainGL16S3R : Fin 8 → GroupAt 16 :=
  ![mainGL16M11, mainGL16M6, mainGL16M9, mainGL16M10, mainGL16M12, mainGL16M13, mainGL16M14,
    mainGL16M15]
private def mainGL16S3B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def mainGL16S3T : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def mainGL16S3N : Fin 8 → Fin 3 → Fin 8 :=
  ![![1, 2, 3], ![0, 4, 5], ![4, 0, 6], ![5, 6, 0], ![2, 1, 7], ![3, 7, 1], ![7, 3, 2], ![6, 5,
    4]]
private def mainGL16S3C : Fin 8 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []],
    ![[], [], []], ![[], [], []]]
private lemma mainGL16S3Size : Nat.card (grp mainGL16S3)=8 := by
  have h := stage mainGL16S3 mainGL16S4 mainGL16S3R (reduce (n:=16) (d:=16) (by decide))
    mainGL16S3B (by decide +kernel) mainGL16S3T (by decide +kernel)
    mainGL16S3N mainGL16S3C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL16S4Size] at h; exact h
private def mainGL16M16 : GroupAt 16 :=
  unit (mat 16 5 12 12 5) (mat 16 13 4 4 13) (by decide +kernel)
private def mainGL16M17 : GroupAt 16 :=
  unit (mat 16 1 8 4 9) (mat 16 1 8 12 9) (by decide +kernel)
private def mainGL16M18 : GroupAt 16 :=
  unit (mat 16 5 12 8 13) (mat 16 13 4 8 5) (by decide +kernel)
private def mainGL16M19 : GroupAt 16 :=
  unit (mat 16 5 8 4 13) (mat 16 13 8 12 5) (by decide +kernel)
private def mainGL16S2R : Fin 8 → GroupAt 16 :=
  ![mainGL16M11, mainGL16M5, mainGL16M7, mainGL16M8, mainGL16M16, mainGL16M17, mainGL16M18,
    mainGL16M19]
private def mainGL16S2B : Fin 3 → List (Fin 4) :=
  ![[1], [0, 0], [2, 2]]
private def mainGL16S2T : Fin 8 → List (Fin 4) :=
  ![[], [0], [2], [3], [0, 2], [0, 3], [2, 3], [0, 2, 3]]
private def mainGL16S2N : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 0, 2, 3], ![0, 1, 4, 5], ![4, 2, 0, 6], ![5, 3, 6, 0], ![2, 4, 1, 7], ![3, 5, 7, 1],
    ![7, 6, 3, 2], ![6, 7, 5, 4]]
private def mainGL16S2C : Fin 8 → Fin 4 → List (Fin 3) :=
  ![![[], [0], [], []], ![[1], [0], [], []], ![[], [0], [2], []], ![[], [0], [], [0, 2]],
    ![[1], [0], [2], []], ![[1], [0], [], [0, 2]], ![[], [0], [2], [0, 2]], ![[1], [0], [2],
    [0, 2]]]
private lemma mainGL16S2Size : Nat.card (grp mainGL16S2)=64 := by
  have h := stage mainGL16S2 mainGL16S3 mainGL16S2R (reduce (n:=16) (d:=8) (by decide))
    mainGL16S2B (by decide +kernel) mainGL16S2T (by decide +kernel)
    mainGL16S2N mainGL16S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL16S3Size] at h; exact h
private def mainGL16S1R : Fin 4 → GroupAt 16 :=
  ![mainGL16M11, mainGL16M0, mainGL16M2, mainGL16M4]
private def mainGL16S1B : Fin 4 → List (Fin 4) :=
  ![[3], [0, 0], [1, 1], [0, 1, 2]]
private def mainGL16S1T : Fin 4 → List (Fin 4) :=
  ![[], [0], [1], [2]]
private def mainGL16S1N : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 2, 3, 0], ![0, 3, 2, 1], ![3, 0, 1, 2], ![2, 1, 0, 3]]
private def mainGL16S1C : Fin 4 → Fin 4 → List (Fin 4) :=
  ![![[], [], [], [0]], ![[1], [2, 2, 2, 3], [2, 2, 2, 3], [0]], ![[2, 3, 3, 3], [2], [1, 3],
    [0, 0, 0]], ![[2, 3, 3, 3], [1, 3], [2], [0, 0, 0]]]
private lemma mainGL16S1Size : Nat.card (grp mainGL16S1)=256 := by
  have h := stage mainGL16S1 mainGL16S2 mainGL16S1R (reduce (n:=16) (d:=4) (by decide))
    mainGL16S1B (by decide +kernel) mainGL16S1T (by decide +kernel)
    mainGL16S1N mainGL16S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL16S2Size] at h; exact h
private def mainGL16M20 : GroupAt 16 :=
  unit (mat 16 12 1 1 0) (mat 16 0 1 1 4) (by decide +kernel)
private def mainGL16M21 : GroupAt 16 :=
  unit (mat 16 1 4 15 11) (mat 16 5 4 15 15) (by decide +kernel)
private def mainGL16M22 : GroupAt 16 :=
  unit (mat 16 0 1 15 15) (mat 16 15 15 1 0) (by decide +kernel)
private def mainGL16S0R : Fin 6 → GroupAt 16 :=
  ![mainGL16M11, mainGL16M1, mainGL16M3, mainGL16M20, mainGL16M21, mainGL16M22]
private def mainGL16S0B : Fin 4 → List (Fin 4) :=
  ![[0], [2], [1, 2, 1], [1, 3, 1, 3]]
private def mainGL16S0T : Fin 6 → List (Fin 4) :=
  ![[], [1], [3], [1, 3], [3, 1], [3, 3]]
private def mainGL16S0N : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 1, 0, 2], ![1, 0, 1, 3], ![2, 4, 2, 5], ![3, 5, 3, 4], ![4, 2, 4, 1], ![5, 3, 5, 0]]
private def mainGL16S0C : Fin 6 → Fin 4 → List (Fin 4) :=
  ![![[0], [], [1], []], ![[0, 0, 0], [], [2], []], ![[0, 0, 1, 1, 1, 3, 2], [], [0, 1, 1, 1,
    1, 2, 3], []], ![[0, 0, 0, 3, 3, 3], [3], [2, 3], [0, 1, 1, 1, 3, 2]], ![[0, 0, 1, 1, 1, 2,
    3], [], [0, 1, 1, 1, 1, 1, 3], [1, 0, 1, 1, 2, 3]], ![[0, 3], [3, 3, 3], [3, 1], []]]
private lemma mainGL16S0Size : Nat.card (grp mainGL16S0)=1536 := by
  have h := stage mainGL16S0 mainGL16S1 mainGL16S0R (reduce (n:=16) (d:=2) (by decide))
    mainGL16S0B (by decide +kernel) mainGL16S0T (by decide +kernel)
    mainGL16S0N mainGL16S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [mainGL16S1Size] at h; exact h
private lemma mainGL16Bridge : grp mainGL16S0=generated 16 mainG := bridge mainG mainGL16S0
    (by decide +kernel)
private lemma mainGL16Size : Nat.card (generated 16 mainG)=1536 := mainGL16Bridge ▸ mainGL16S0Size
-- Decimal normalization of the ambient order and finite index.
set_option maxRecDepth 4096 in
private lemma mainGL16Index : (generated 16 mainG).index=16 := by
  have h := (generated 16 mainG).index_mul_card; rw [mainGL16Size] at h
  have a : Nat.card (GroupAt 16)=24576 := ambient2 3
  rw [a] at h; omega
private def mainGL16O0VPart0 : Array (V2 16) :=
  #[(0, 1), (8, 3), (2, 1), (1, 0), (0, 9), (8, 11), (14, 3), (11, 8), (14, 11), (14, 7), (0,
    5), (15, 14)]
private def mainGL16O0VPart1 : Array (V2 16) :=
  #[(11, 4), (15, 11), (7, 2), (15, 15), (2, 9), (9, 0), (3, 8), (2, 13), (8, 15), (5, 2), (9,
    4), (5, 1)]
private def mainGL16O0VPart2 : Array (V2 16) :=
  #[(13, 14), (13, 5), (2, 5), (8, 7), (13, 2), (0, 3), (9, 2), (10, 5), (5, 0), (5, 6), (1,
    3), (5, 12)]
private def mainGL16O0VPart3 : Array (V2 16) :=
  #[(15, 1), (9, 8), (5, 13), (5, 10), (9, 5), (13, 13), (15, 9), (12, 1), (9, 15), (11, 9),
    (13, 9), (1, 4)]
private def mainGL16O0VPart4 : Array (V2 16) :=
  #[(7, 13), (14, 15), (0, 13), (7, 14), (3, 4), (7, 3), (15, 2), (7, 7), (5, 14), (8, 1), (11,
    14), (6, 15)]
private def mainGL16O0VPart5 : Array (V2 16) :=
  #[(7, 8), (7, 10), (7, 12), (13, 11), (3, 0), (7, 6), (11, 7), (15, 7), (5, 11), (12, 11),
    (3, 13), (5, 15)]
private def mainGL16O0VPart6 : Array (V2 16) :=
  #[(8, 9), (3, 14), (6, 7), (15, 8), (15, 10), (3, 1), (15, 12), (5, 3), (6, 3), (3, 10), (7,
    5), (9, 7)]
private def mainGL16O0VPart7 : Array (V2 16) :=
  #[(11, 6), (7, 4), (11, 11), (11, 13), (15, 0), (1, 11), (2, 15), (11, 3), (7, 11), (13, 15),
    (1, 6), (11, 15)]
private def mainGL16O0VPart8 : Array (V2 16) :=
  #[(3, 12), (13, 7), (11, 1), (12, 7), (5, 7), (1, 14), (10, 1), (12, 3), (4, 5), (6, 9), (5,
    4), (13, 1)]
private def mainGL16O0VPart9 : Array (V2 16) :=
  #[(1, 7), (14, 5), (7, 15), (13, 3), (11, 0), (15, 6), (3, 15), (9, 10), (0, 11), (1, 2),
    (10, 13), (13, 0)]
private def mainGL16O0VPart10 : Array (V2 16) :=
  #[(13, 6), (9, 11), (13, 12), (7, 9), (1, 8), (13, 10), (1, 13), (5, 5), (7, 1), (12, 9),
    (15, 5), (11, 5)]
private def mainGL16O0VPart11 : Array (V2 16) :=
  #[(9, 6), (3, 5), (13, 4), (1, 9), (5, 8), (3, 9), (9, 9), (5, 9), (1, 5), (1, 12), (9, 3),
    (1, 1)]
private def mainGL16O0VPart12 : Array (V2 16) :=
  #[(12, 5), (11, 2), (6, 11), (4, 15), (10, 3), (15, 4), (15, 3), (10, 11), (10, 9), (1, 10),
    (9, 1), (1, 15)]
private def mainGL16O0VPart13 : Array (V2 16) :=
  #[(13, 8), (14, 13), (15, 13), (11, 10), (9, 13), (0, 15), (14, 9), (9, 14), (9, 12), (10,
    15), (8, 5), (4, 9)]
private def mainGL16O0VPart14 : Array (V2 16) :=
  #[(2, 3), (3, 6), (6, 5), (4, 11), (2, 11), (4, 7), (6, 13), (7, 0), (4, 3), (2, 7), (3, 2),
    (12, 13)]
private def mainGL16O0VPart15 : Array (V2 16) :=
  #[(3, 3), (3, 11), (3, 7), (11, 12), (12, 15), (4, 13), (6, 1), (0, 7), (10, 7), (4, 1), (8,
    13), (14, 1)]
private def mainGL16O0V (i : Fin 192) : V2 16 :=
  ((if i.val < 96 then (if i.val < 48 then (if i.val < 24 then (if i.val < 12 then
    mainGL16O0VPart0 else mainGL16O0VPart1) else (if i.val < 36 then mainGL16O0VPart2 else
    mainGL16O0VPart3)) else (if i.val < 72 then (if i.val < 60 then mainGL16O0VPart4 else
    mainGL16O0VPart5) else (if i.val < 84 then mainGL16O0VPart6 else mainGL16O0VPart7))) else
    (if i.val < 144 then (if i.val < 120 then (if i.val < 108 then mainGL16O0VPart8 else
    mainGL16O0VPart9) else (if i.val < 132 then mainGL16O0VPart10 else mainGL16O0VPart11)) else
    (if i.val < 168 then (if i.val < 156 then mainGL16O0VPart12 else mainGL16O0VPart13) else
    (if i.val < 180 then mainGL16O0VPart14 else mainGL16O0VPart15))))).getD (i.val%12) (0, 0)

private def mainGL16O0WPart0 : Array (List (Fin 4)) :=
  #[[], [0], [2], [3], [0, 0], [0, 1], [0, 2], [0, 3], [2, 0], [2, 1], [2, 2], [2, 3]]
private def mainGL16O0WPart1 : Array (List (Fin 4)) :=
  #[[3, 0], [3, 1], [3, 2], [3, 3], [0, 0, 2], [0, 0, 3], [0, 1, 3], [0, 2, 1], [0, 2, 2], [0,
    2, 3], [0, 3, 0], [0, 3, 1]]
private def mainGL16O0WPart2 : Array (List (Fin 4)) :=
  #[[0, 3, 2], [0, 3, 3], [2, 0, 1], [2, 0, 2], [2, 0, 3], [2, 1, 2], [2, 1, 3], [2, 2, 2], [2,
    2, 3], [2, 3, 0], [2, 3, 1], [2, 3, 2]]
private def mainGL16O0WPart3 : Array (List (Fin 4)) :=
  #[[2, 3, 3], [3, 0, 0], [3, 0, 1], [3, 0, 2], [3, 0, 3], [3, 1, 0], [3, 1, 2], [3, 1, 3], [3,
    2, 1], [3, 2, 3], [3, 3, 0], [3, 3, 1]]
private def mainGL16O0WPart4 : Array (List (Fin 4)) :=
  #[[3, 3, 2], [0, 0, 2, 1], [0, 0, 2, 2], [0, 0, 2, 3], [0, 0, 3, 0], [0, 0, 3, 1], [0, 0, 3,
    2], [0, 0, 3, 3], [0, 1, 3, 2], [0, 2, 1, 2], [0, 2, 1, 3], [0, 2, 2, 2]]
private def mainGL16O0WPart5 : Array (List (Fin 4)) :=
  #[[0, 2, 2, 3], [0, 2, 3, 0], [0, 2, 3, 2], [0, 2, 3, 3], [0, 3, 0, 0], [0, 3, 0, 2], [0, 3,
    0, 3], [0, 3, 1, 0], [0, 3, 1, 2], [0, 3, 1, 3], [0, 3, 2, 1], [0, 3, 3, 2]]
private def mainGL16O0WPart6 : Array (List (Fin 4)) :=
  #[[2, 0, 1, 2], [2, 0, 1, 3], [2, 0, 2, 2], [2, 0, 2, 3], [2, 0, 3, 0], [2, 0, 3, 1], [2, 0,
    3, 2], [2, 0, 3, 3], [2, 1, 2, 2], [2, 1, 3, 0], [2, 1, 3, 1], [2, 1, 3, 3]]
private def mainGL16O0WPart7 : Array (List (Fin 4)) :=
  #[[2, 2, 2, 3], [2, 2, 3, 0], [2, 2, 3, 3], [2, 3, 0, 1], [2, 3, 0, 2], [2, 3, 0, 3], [2, 3,
    1, 3], [2, 3, 2, 1], [2, 3, 2, 3], [2, 3, 3, 0], [2, 3, 3, 1], [2, 3, 3, 2]]
private def mainGL16O0WPart8 : Array (List (Fin 4)) :=
  #[[3, 0, 0, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 0, 3, 3], [3, 1, 0, 2], [3, 1, 2, 1], [3, 1,
    2, 3], [3, 1, 3, 0], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 2, 1, 2]]
private def mainGL16O0WPart9 : Array (List (Fin 4)) :=
  #[[3, 2, 3, 0], [3, 2, 3, 3], [3, 3, 0, 0], [3, 3, 0, 2], [3, 3, 1, 0], [3, 3, 1, 2], [3, 3,
    1, 3], [3, 3, 2, 1], [0, 0, 2, 1, 2], [0, 0, 2, 1, 3], [0, 0, 2, 2, 2], [0, 0, 2, 2, 3]]
private def mainGL16O0WPart10 : Array (List (Fin 4)) :=
  #[[0, 0, 2, 3, 0], [0, 0, 2, 3, 1], [0, 0, 2, 3, 2], [0, 0, 2, 3, 3], [0, 0, 3, 0, 0], [0, 0,
    3, 0, 2], [0, 0, 3, 0, 3], [0, 0, 3, 1, 0], [0, 0, 3, 1, 2], [0, 0, 3, 1, 3], [0, 0, 3, 3,
    2], [0, 1, 3, 2, 1]]
private def mainGL16O0WPart11 : Array (List (Fin 4)) :=
  #[[0, 2, 1, 3, 0], [0, 2, 1, 3, 3], [0, 2, 2, 3, 0], [0, 2, 2, 3, 3], [0, 2, 3, 0, 2], [0, 2,
    3, 0, 3], [0, 2, 3, 2, 1], [0, 2, 3, 2, 3], [0, 2, 3, 3, 2], [0, 3, 0, 0, 0], [0, 3, 0, 2,
    1], [0, 3, 0, 3, 0]]
private def mainGL16O0WPart12 : Array (List (Fin 4)) :=
  #[[0, 3, 0, 3, 3], [0, 3, 1, 2, 1], [0, 3, 1, 2, 3], [0, 3, 1, 3, 1], [0, 3, 1, 3, 2], [0, 3,
    1, 3, 3], [0, 3, 2, 1, 2], [0, 3, 3, 2, 3], [2, 0, 1, 2, 2], [2, 0, 2, 2, 3], [2, 0, 2, 3,
    3], [2, 0, 3, 0, 1]]
private def mainGL16O0WPart13 : Array (List (Fin 4)) :=
  #[[2, 0, 3, 0, 2], [2, 0, 3, 1, 3], [2, 0, 3, 3, 0], [2, 0, 3, 3, 1], [2, 0, 3, 3, 2], [2, 1,
    2, 2, 2], [2, 1, 3, 1, 3], [2, 2, 2, 3, 0], [2, 2, 2, 3, 2], [2, 3, 0, 3, 3], [2, 3, 2, 1,
    3], [2, 3, 2, 3, 3]]
private def mainGL16O0WPart14 : Array (List (Fin 4)) :=
  #[[2, 3, 3, 0, 3], [3, 0, 1, 2, 1], [3, 0, 2, 1, 3], [3, 0, 3, 3, 1], [3, 1, 0, 2, 3], [3, 1,
    3, 0, 1], [3, 1, 3, 1, 2], [3, 1, 3, 3, 0], [3, 2, 1, 2, 3], [3, 2, 3, 3, 0], [3, 3, 0, 2,
    1], [3, 3, 1, 3, 3]]
private def mainGL16O0WPart15 : Array (List (Fin 4)) :=
  #[[0, 0, 2, 2, 3, 3], [0, 0, 2, 3, 2, 1], [0, 0, 2, 3, 3, 2], [0, 0, 3, 0, 0, 0], [0, 0, 3,
    0, 3, 3], [0, 0, 3, 1, 3, 1], [0, 0, 3, 1, 3, 2], [0, 2, 3, 2, 1, 3], [0, 3, 0, 2, 1, 3],
    [0, 3, 2, 1, 2, 3], [2, 0, 1, 2, 2, 2], [2, 0, 3, 3, 0, 3]]
private def mainGL16O0W (i : Fin 192) : List (Fin 4) :=
  ((if i.val < 96 then (if i.val < 48 then (if i.val < 24 then (if i.val < 12 then
    mainGL16O0WPart0 else mainGL16O0WPart1) else (if i.val < 36 then mainGL16O0WPart2 else
    mainGL16O0WPart3)) else (if i.val < 72 then (if i.val < 60 then mainGL16O0WPart4 else
    mainGL16O0WPart5) else (if i.val < 84 then mainGL16O0WPart6 else mainGL16O0WPart7))) else
    (if i.val < 144 then (if i.val < 120 then (if i.val < 108 then mainGL16O0WPart8 else
    mainGL16O0WPart9) else (if i.val < 132 then mainGL16O0WPart10 else mainGL16O0WPart11)) else
    (if i.val < 168 then (if i.val < 156 then mainGL16O0WPart12 else mainGL16O0WPart13) else
    (if i.val < 180 then mainGL16O0WPart14 else mainGL16O0WPart15))))).getD (i.val%12) []

private def mainGL16O0NPart0 : Array (Fin 4 → Fin 192) :=
  #[![1, 0, 2, 3], ![4, 5, 6, 7], ![8, 9, 10, 11], ![12, 13, 14, 15], ![5, 4, 16, 17], ![0, 1,
    8, 18], ![2, 19, 20, 21], ![22, 23, 24, 25], ![16, 26, 27, 28], ![19, 2, 29, 30], ![20, 10,
    31, 32], ![33, 34, 35, 36]]
private def mainGL16O0NPart1 : Array (Fin 4 → Fin 192) :=
  #[![37, 38, 39, 40], ![41, 3, 42, 43], ![28, 44, 32, 45], ![46, 47, 48, 0], ![6, 49, 50, 51],
    ![52, 53, 54, 55], ![47, 46, 56, 38], ![49, 6, 57, 58], ![50, 27, 59, 60], ![61, 45, 62,
    63], ![64, 55, 65, 66], ![67, 7, 68, 69]]
private def mainGL16O0NPart2 : Array (Fin 4 → Fin 192) :=
  #[![11, 70, 60, 34], ![53, 52, 71, 1], ![9, 8, 72, 73], ![10, 20, 74, 75], ![76, 77, 78, 79],
    ![72, 29, 80, 64], ![81, 82, 52, 83], ![74, 80, 4, 84], ![85, 66, 81, 86], ![65, 87, 88,
    89], ![70, 11, 25, 90], ![60, 91, 84, 92]]
private def mainGL16O0NPart3 : Array (Fin 4 → Fin 192) :=
  #[![93, 94, 95, 2], ![96, 92, 76, 67], ![13, 12, 97, 5], ![14, 98, 85, 68], ![91, 60, 83,
    99], ![92, 96, 100, 29], ![97, 101, 66, 102], ![103, 104, 105, 106], ![98, 14, 107, 74],
    ![108, 21, 15, 109], ![110, 18, 111, 103], ![112, 15, 113, 114]]
private def mainGL16O0NPart4 : Array (Fin 4 → Fin 192) :=
  #[![79, 115, 86, 105], ![26, 16, 116, 117], ![27, 50, 118, 119], ![120, 121, 122, 123],
    ![124, 25, 125, 126], ![127, 17, 128, 129], ![21, 108, 119, 77], ![23, 22, 130, 4], ![51,
    131, 75, 121], ![29, 72, 102, 37], ![132, 100, 22, 133], ![31, 102, 5, 115]]
private def mainGL16O0NPart5 : Array (Fin 4 → Fin 192) :=
  #[![134, 40, 94, 135], ![125, 83, 136, 137], ![119, 138, 115, 139], ![82, 81, 140, 6], ![141,
    107, 33, 41], ![24, 142, 134, 42], ![143, 32, 87, 144], ![107, 141, 82, 57], ![130, 145,
    40, 146], ![43, 147, 148, 149], ![142, 24, 150, 118], ![36, 84, 135, 151]]
private def mainGL16O0NPart6 : Array (Fin 4 → Fin 192) :=
  #[![116, 57, 152, 124], ![94, 93, 47, 87], ![118, 152, 1, 153], ![106, 126, 132, 154], ![39,
    155, 156, 98], ![44, 28, 55, 157], ![32, 143, 153, 107], ![158, 159, 160, 8], ![102, 31,
    161, 125], ![153, 63, 17, 48], ![68, 30, 91, 162], ![45, 61, 46, 9]]
private def mainGL16O0NPart7 : Array (Fin 4 → Fin 192) :=
  #[![163, 71, 164, 131], ![156, 154, 30, 46], ![126, 106, 77, 10], ![34, 33, 53, 26], ![35,
    140, 163, 143], ![133, 113, 41, 165], ![109, 109, 103, 24], ![140, 35, 137, 166], ![38, 37,
    123, 167], ![128, 73, 138, 168], ![84, 36, 18, 71], ![135, 136, 131, 104]]
private def mainGL16O0NPart8 : Array (Fin 4 → Fin 192) :=
  #[![3, 41, 28, 160], ![123, 169, 154, 148], ![155, 39, 67, 170], ![144, 171, 90, 12], ![42,
    58, 143, 172], ![58, 42, 64, 93], ![146, 59, 166, 65], ![129, 173, 151, 85], ![147, 43,
    174, 141], ![148, 151, 144, 81], ![175, 86, 58, 13], ![55, 64, 63, 176]]
private def mainGL16O0NPart9 : Array (Fin 4 → Fin 192) :=
  #[![137, 54, 139, 59], ![177, 90, 43, 14], ![139, 164, 158, 72], ![48, 178, 126, 80], ![164,
    139, 120, 127], ![56, 89, 106, 128], ![138, 119, 133, 179], ![178, 48, 96, 108], ![57, 116,
    146, 112], ![159, 158, 12, 155], ![59, 146, 0, 169], ![149, 114, 159, 180]]
private def mainGL16O0NPart10 : Array (Fin 4 → Fin 192) :=
  #[![113, 133, 175, 142], ![131, 51, 38, 177], ![75, 181, 169, 150], ![100, 132, 182, 16],
    ![183, 150, 61, 110], ![54, 137, 149, 111], ![181, 75, 155, 184], ![150, 183, 93, 116],
    ![71, 163, 114, 152], ![69, 185, 186, 134], ![63, 153, 180, 186], ![89, 56, 92, 31]]
private def mainGL16O0NPart11 : Array (Fin 4 → Fin 192) :=
  #[![169, 123, 7, 97], ![121, 120, 13, 19], ![88, 180, 73, 53], ![114, 149, 121, 20], ![62,
    95, 178, 181], ![83, 125, 110, 174], ![95, 62, 89, 187], ![15, 112, 79, 171], ![180, 88,
    108, 147], ![7, 67, 11, 95], ![87, 65, 127, 188], ![182, 78, 142, 161]]
private def mainGL16O0NPart12 : Array (Fin 4 → Fin 192) :=
  #[![184, 167, 157, 22], ![30, 68, 124, 82], ![152, 118, 187, 39], ![185, 69, 188, 183],
    ![186, 186, 99, 132], ![136, 135, 117, 23], ![25, 124, 36, 189], ![105, 105, 184, 94],
    ![80, 74, 190, 113], ![145, 130, 183, 44], ![66, 85, 34, 27], ![77, 76, 23, 49]]
private def mainGL16O0NPart13 : Array (Fin 4 → Fin 192) :=
  #[![78, 182, 145, 91], ![90, 177, 129, 54], ![111, 117, 181, 191], ![115, 79, 3, 130], ![86,
    175, 44, 173], ![190, 161, 49, 88], ![168, 168, 104, 145], ![73, 128, 112, 100], ![18, 110,
    51, 182], ![170, 174, 176, 33], ![161, 190, 26, 156], ![171, 144, 191, 35]]
private def mainGL16O0NPart14 : Array (Fin 4 → Fin 192) :=
  #[![191, 162, 173, 101], ![101, 97, 141, 70], ![188, 188, 189, 76], ![189, 99, 168, 62],
    ![162, 191, 147, 163], ![104, 103, 165, 96], ![165, 165, 167, 61], ![122, 160, 101, 138],
    ![167, 184, 172, 78], ![157, 157, 69, 56], ![117, 111, 37, 158], ![99, 189, 109, 47]]
private def mainGL16O0NPart15 : Array (Fin 4 → Fin 192) :=
  #[![40, 134, 45, 50], ![160, 122, 98, 190], ![154, 156, 70, 185], ![17, 127, 21, 140], ![179,
    176, 177, 52], ![173, 129, 170, 164], ![151, 148, 179, 159], ![166, 187, 9, 175], ![174,
    170, 171, 120], ![176, 179, 162, 122], ![187, 166, 19, 136], ![172, 172, 185, 178]]
private def mainGL16O0N (i : Fin 192) : Fin 4 → Fin 192 :=
  ((if i.val < 96 then (if i.val < 48 then (if i.val < 24 then (if i.val < 12 then
    mainGL16O0NPart0 else mainGL16O0NPart1) else (if i.val < 36 then mainGL16O0NPart2 else
    mainGL16O0NPart3)) else (if i.val < 72 then (if i.val < 60 then mainGL16O0NPart4 else
    mainGL16O0NPart5) else (if i.val < 84 then mainGL16O0NPart6 else mainGL16O0NPart7))) else
    (if i.val < 144 then (if i.val < 120 then (if i.val < 108 then mainGL16O0NPart8 else
    mainGL16O0NPart9) else (if i.val < 132 then mainGL16O0NPart10 else mainGL16O0NPart11)) else
    (if i.val < 168 then (if i.val < 156 then mainGL16O0NPart12 else mainGL16O0NPart13) else
    (if i.val < 180 then mainGL16O0NPart14 else mainGL16O0NPart15))))).getD (i.val%12) (fun _
    => 0)

private def mainGL16TagAtPart0 : Array (ℕ) :=
  #[192, 0, 192, 29, 192, 10, 192, 187, 192, 4, 192, 116]
private def mainGL16TagAtPart1 : Array (ℕ) :=
  #[192, 50, 192, 161, 3, 143, 117, 34, 47, 140, 94, 108]
private def mainGL16TagAtPart2 : Array (ℕ) :=
  #[124, 135, 153, 89, 141, 126, 101, 155, 192, 2, 192, 168]
private def mainGL16TagAtPart3 : Array (ℕ) :=
  #[192, 26, 192, 177, 192, 16, 192, 172, 192, 19, 192, 90]
private def mainGL16TagAtPart4 : Array (ℕ) :=
  #[64, 77, 178, 180, 52, 133, 169, 182, 18, 137, 81, 181]
private def mainGL16TagAtPart5 : Array (ℕ) :=
  #[96, 70, 73, 114, 192, 189, 192, 176, 192, 104, 192, 173]
private def mainGL16TagAtPart6 : Array (ℕ) :=
  #[192, 167, 192, 171, 192, 185, 192, 147, 32, 23, 21, 79]
private def mainGL16TagAtPart7 : Array (ℕ) :=
  #[106, 127, 33, 100, 136, 139, 39, 68, 35, 38, 56, 71]
private def mainGL16TagAtPart8 : Array (ℕ) :=
  #[192, 186, 192, 80, 192, 170, 192, 74, 192, 105, 192, 146]
private def mainGL16TagAtPart9 : Array (ℕ) :=
  #[192, 174, 192, 59, 175, 128, 14, 53, 85, 82, 65, 55]
private def mainGL16TagAtPart10 : Array (ℕ) :=
  #[60, 123, 61, 92, 62, 48, 51, 110, 192, 57, 192, 1]
private def mainGL16TagAtPart11 : Array (ℕ) :=
  #[192, 166, 192, 27, 192, 72, 192, 5, 192, 190, 192, 20]
private def mainGL16TagAtPart12 : Array (ℕ) :=
  #[17, 154, 30, 142, 22, 40, 132, 83, 37, 138, 115, 121]
private def mainGL16TagAtPart13 : Array (ℕ) :=
  #[164, 160, 163, 44, 192, 102, 192, 148, 192, 31, 192, 188]
private def mainGL16TagAtPart14 : Array (ℕ) :=
  #[192, 152, 192, 151, 192, 118, 192, 165, 112, 98, 145, 91]
private def mainGL16TagAtPart15 : Array (ℕ) :=
  #[12, 131, 84, 66, 7, 45, 159, 86, 183, 87, 58, 95]
private def mainGL16TagAtPart16 : Array (ℕ) :=
  #[192, 43, 192, 103, 192, 144, 192, 99, 192, 129, 192, 69]
private def mainGL16TagAtPart17 : Array (ℕ) :=
  #[192, 179, 192, 184, 119, 107, 28, 111, 134, 25, 120, 97]
private def mainGL16TagAtPart18 : Array (ℕ) :=
  #[156, 46, 125, 63, 122, 41, 24, 93, 192, 191, 192, 6]
private def mainGL16TagAtPart19 : Array (ℕ) :=
  #[192, 109, 192, 9, 192, 162, 192, 8, 192, 157, 192, 49]
private def mainGL16TagAtPart20 : Array (ℕ) :=
  #[88, 36, 54, 150, 149, 130, 113, 67, 75, 42, 76, 13]
private def mainGL16TagAtPart21 : Array (ℕ) :=
  #[78, 158, 11, 15]
private def mainGL16TagAt (i : Fin 256) : ℕ :=
  ((if i.val < 132 then (if i.val < 60 then (if i.val < 24 then (if i.val < 12 then
    mainGL16TagAtPart0 else mainGL16TagAtPart1) else (if i.val < 36 then mainGL16TagAtPart2
    else (if i.val < 48 then mainGL16TagAtPart3 else mainGL16TagAtPart4))) else (if i.val < 96
    then (if i.val < 72 then mainGL16TagAtPart5 else (if i.val < 84 then mainGL16TagAtPart6
    else mainGL16TagAtPart7)) else (if i.val < 108 then mainGL16TagAtPart8 else (if i.val < 120
    then mainGL16TagAtPart9 else mainGL16TagAtPart10)))) else (if i.val < 192 then (if i.val <
    156 then (if i.val < 144 then mainGL16TagAtPart11 else mainGL16TagAtPart12) else (if i.val
    < 168 then mainGL16TagAtPart13 else (if i.val < 180 then mainGL16TagAtPart14 else
    mainGL16TagAtPart15))) else (if i.val < 228 then (if i.val < 204 then mainGL16TagAtPart16
    else (if i.val < 216 then mainGL16TagAtPart17 else mainGL16TagAtPart18)) else (if i.val <
    240 then mainGL16TagAtPart19 else (if i.val < 252 then mainGL16TagAtPart20 else
    mainGL16TagAtPart21)))))).getD (i.val%12) 192

private def mainGL16Tag (v : V2 16) : ℕ :=
  mainGL16TagAt ⟨v.1.val*16+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma mainGL16O0Data : orbit (grp mainGL16S0) (0, 1)=
    {v | 0≤mainGL16Tag v ∧ mainGL16Tag v<192} ∧ Nat.card (orbit (grp mainGL16S0) (0, 1))=192 := by
  have eq := orbitCert mainGL16S0 mainGL16O0V mainGL16O0W mainGL16O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp mainGL16S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 192,mainGL16Tag (mainGL16O0V i)=0+i.val := by decide +kernel
  have incl : Set.range mainGL16O0V ⊆ {v | 0≤mainGL16Tag v ∧ mainGL16Tag v<192} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ mainGL16Tag _ ∧ mainGL16Tag _ < _; rw [back]; omega
  have inj : Function.Injective mainGL16O0V := by
    intro i j h; apply Fin.ext; have z := congrArg mainGL16Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range mainGL16O0V = {v | 0≤mainGL16Tag v ∧ mainGL16Tag v<192} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma mainGL16Orbit : (∀ v : V2 16,primitive v ↔ v∈orbit (grp mainGL16S0) (0, 1)) ∧
    Nat.card (orbit (grp mainGL16S0) (0, 1))=192 := by
  refine ⟨?_, mainGL16O0Data.2⟩
  intro v; rw [mainGL16O0Data.1]
  exact (by decide +kernel : ∀ x : V2 16,primitive x ↔ (0≤mainGL16Tag x ∧ mainGL16Tag x<192)) v
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def auxG : List Entries :=
  [(13, 2, 14, 11), (1, 1, 15, 0), (1, 0, 7, 7)]
private def auxGL2M0 : GroupAt 2 :=
  unit (mat 2 1 0 0 1) (mat 2 1 0 0 1) (by decide +kernel)
private def auxGL2M1 : GroupAt 2 :=
  unit (mat 2 1 1 1 0) (mat 2 0 1 1 1) (by decide +kernel)
private def auxGL2M2 : GroupAt 2 :=
  unit (mat 2 1 0 1 1) (mat 2 1 0 1 1) (by decide +kernel)
private def auxGL2S0 : Fin 3 → GroupAt 2 :=
  ![auxGL2M0, auxGL2M1, auxGL2M2]
private def auxGL2S1 : Fin 0 → GroupAt 2 := Fin.elim0
private lemma auxGL2S1Size : Nat.card (grp auxGL2S1)=1 := emp _
private def auxGL2M3 : GroupAt 2 :=
  unit (mat 2 0 1 1 1) (mat 2 1 1 1 0) (by decide +kernel)
private def auxGL2M4 : GroupAt 2 :=
  unit (mat 2 0 1 1 0) (mat 2 0 1 1 0) (by decide +kernel)
private def auxGL2M5 : GroupAt 2 :=
  unit (mat 2 1 1 0 1) (mat 2 1 1 0 1) (by decide +kernel)
private def auxGL2S0R : Fin 6 → GroupAt 2 :=
  ![auxGL2M0, auxGL2M1, auxGL2M2, auxGL2M3, auxGL2M4, auxGL2M5]
private def auxGL2S0B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def auxGL2S0T : Fin 6 → List (Fin 3) :=
  ![[], [1], [2], [1, 1], [1, 2], [2, 1]]
private def auxGL2S0N : Fin 6 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![1, 3, 4], ![2, 5, 0], ![3, 0, 5], ![4, 2, 1], ![5, 4, 3]]
private def auxGL2S0C : Fin 6 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []]]
private lemma auxGL2S0Size : Nat.card (grp auxGL2S0)=6 := by
  have h := stage auxGL2S0 auxGL2S1 auxGL2S0R (reduce (n:=2) (d:=2) (by decide))
    auxGL2S0B (by decide +kernel) auxGL2S0T (by decide +kernel)
    auxGL2S0N auxGL2S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL2S1Size] at h; exact h
private lemma auxGL2Bridge : grp auxGL2S0=generated 2 auxG := bridge auxG auxGL2S0
    (by decide +kernel)
private lemma auxGL2Size : Nat.card (generated 2 auxG)=6 := auxGL2Bridge ▸ auxGL2S0Size
private lemma auxGL2Index : (generated 2 auxG).index=1 := by
  have h := (generated 2 auxG).index_mul_card; rw [auxGL2Size] at h
  have a : Nat.card (GroupAt 2)=6 := ambient2 0
  rw [a] at h; omega
private def auxGL4M0 : GroupAt 4 :=
  unit (mat 4 1 2 2 3) (mat 4 1 2 2 3) (by decide +kernel)
private def auxGL4M1 : GroupAt 4 :=
  unit (mat 4 1 1 3 0) (mat 4 0 3 1 1) (by decide +kernel)
private def auxGL4M2 : GroupAt 4 :=
  unit (mat 4 1 0 3 3) (mat 4 1 0 3 3) (by decide +kernel)
private def auxGL4S0 : Fin 3 → GroupAt 4 :=
  ![auxGL4M0, auxGL4M1, auxGL4M2]
private def auxGL4M3 : GroupAt 4 :=
  unit (mat 4 3 0 0 3) (mat 4 3 0 0 3) (by decide +kernel)
private def auxGL4S1 : Fin 2 → GroupAt 4 :=
  ![auxGL4M0, auxGL4M3]
private def auxGL4S2 : Fin 0 → GroupAt 4 := Fin.elim0
private lemma auxGL4S2Size : Nat.card (grp auxGL4S2)=1 := emp _
private def auxGL4M4 : GroupAt 4 :=
  unit (mat 4 1 0 0 1) (mat 4 1 0 0 1) (by decide +kernel)
private def auxGL4M5 : GroupAt 4 :=
  unit (mat 4 3 2 2 1) (mat 4 3 2 2 1) (by decide +kernel)
private def auxGL4S1R : Fin 4 → GroupAt 4 :=
  ![auxGL4M4, auxGL4M0, auxGL4M3, auxGL4M5]
private def auxGL4S1B : Fin 0 → List (Fin 2) :=
  Fin.elim0
private def auxGL4S1T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def auxGL4S1N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def auxGL4S1C : Fin 4 → Fin 2 → List (Fin 0) :=
  ![![[], []], ![[], []], ![[], []], ![[], []]]
private lemma auxGL4S1Size : Nat.card (grp auxGL4S1)=4 := by
  have h := stage auxGL4S1 auxGL4S2 auxGL4S1R (reduce (n:=4) (d:=4) (by decide))
    auxGL4S1B (by decide +kernel) auxGL4S1T (by decide +kernel)
    auxGL4S1N auxGL4S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL4S2Size] at h; exact h
private def auxGL4M6 : GroupAt 4 :=
  unit (mat 4 0 1 3 3) (mat 4 3 3 1 0) (by decide +kernel)
private def auxGL4M7 : GroupAt 4 :=
  unit (mat 4 0 3 3 0) (mat 4 0 3 3 0) (by decide +kernel)
private def auxGL4M8 : GroupAt 4 :=
  unit (mat 4 1 1 0 3) (mat 4 1 1 0 3) (by decide +kernel)
private def auxGL4S0R : Fin 6 → GroupAt 4 :=
  ![auxGL4M4, auxGL4M1, auxGL4M2, auxGL4M6, auxGL4M7, auxGL4M8]
private def auxGL4S0B : Fin 2 → List (Fin 3) :=
  ![[0], [1, 1, 1]]
private def auxGL4S0T : Fin 6 → List (Fin 3) :=
  ![[], [1], [2], [1, 1], [1, 2], [2, 1]]
private def auxGL4S0N : Fin 6 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![1, 3, 4], ![2, 5, 0], ![3, 0, 5], ![4, 2, 1], ![5, 4, 3]]
private def auxGL4S0C : Fin 6 → Fin 3 → List (Fin 2) :=
  ![![[0], [], []], ![[0], [], []], ![[0, 1], [], []], ![[0], [1], [1]], ![[0, 1], [], []],
    ![[0, 1], [1], [1]]]
private lemma auxGL4S0Size : Nat.card (grp auxGL4S0)=24 := by
  have h := stage auxGL4S0 auxGL4S1 auxGL4S0R (reduce (n:=4) (d:=2) (by decide))
    auxGL4S0B (by decide +kernel) auxGL4S0T (by decide +kernel)
    auxGL4S0N auxGL4S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL4S1Size] at h; exact h
private lemma auxGL4Bridge : grp auxGL4S0=generated 4 auxG := bridge auxG auxGL4S0
    (by decide +kernel)
private lemma auxGL4Size : Nat.card (generated 4 auxG)=24 := auxGL4Bridge ▸ auxGL4S0Size
private lemma auxGL4Index : (generated 4 auxG).index=4 := by
  have h := (generated 4 auxG).index_mul_card; rw [auxGL4Size] at h
  have a : Nat.card (GroupAt 4)=96 := ambient2 1
  rw [a] at h; omega
private def auxGL8M0 : GroupAt 8 :=
  unit (mat 8 5 2 6 3) (mat 8 1 2 6 7) (by decide +kernel)
private def auxGL8M1 : GroupAt 8 :=
  unit (mat 8 1 1 7 0) (mat 8 0 7 1 1) (by decide +kernel)
private def auxGL8M2 : GroupAt 8 :=
  unit (mat 8 1 0 7 7) (mat 8 1 0 7 7) (by decide +kernel)
private def auxGL8S0 : Fin 3 → GroupAt 8 :=
  ![auxGL8M0, auxGL8M1, auxGL8M2]
private def auxGL8M3 : GroupAt 8 :=
  unit (mat 8 7 0 0 7) (mat 8 7 0 0 7) (by decide +kernel)
private def auxGL8S1 : Fin 2 → GroupAt 8 :=
  ![auxGL8M0, auxGL8M3]
private def auxGL8M4 : GroupAt 8 :=
  unit (mat 8 5 0 0 5) (mat 8 5 0 0 5) (by decide +kernel)
private def auxGL8S2 : Fin 1 → GroupAt 8 :=
  ![auxGL8M4]
private def auxGL8S3 : Fin 0 → GroupAt 8 := Fin.elim0
private lemma auxGL8S3Size : Nat.card (grp auxGL8S3)=1 := emp _
private def auxGL8M5 : GroupAt 8 :=
  unit (mat 8 1 0 0 1) (mat 8 1 0 0 1) (by decide +kernel)
private def auxGL8S2R : Fin 2 → GroupAt 8 :=
  ![auxGL8M5, auxGL8M4]
private def auxGL8S2B : Fin 0 → List (Fin 1) :=
  Fin.elim0
private def auxGL8S2T : Fin 2 → List (Fin 1) :=
  ![[], [0]]
private def auxGL8S2N : Fin 2 → Fin 1 → Fin 2 :=
  ![![1], ![0]]
private def auxGL8S2C : Fin 2 → Fin 1 → List (Fin 0) :=
  ![![[]], ![[]]]
private lemma auxGL8S2Size : Nat.card (grp auxGL8S2)=2 := by
  have h := stage auxGL8S2 auxGL8S3 auxGL8S2R (reduce (n:=8) (d:=8) (by decide))
    auxGL8S2B (by decide +kernel) auxGL8S2T (by decide +kernel)
    auxGL8S2N auxGL8S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL8S3Size] at h; exact h
private def auxGL8M6 : GroupAt 8 :=
  unit (mat 8 3 6 2 5) (mat 8 7 6 2 1) (by decide +kernel)
private def auxGL8S1R : Fin 4 → GroupAt 8 :=
  ![auxGL8M5, auxGL8M0, auxGL8M3, auxGL8M6]
private def auxGL8S1B : Fin 1 → List (Fin 2) :=
  ![[0, 0]]
private def auxGL8S1T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def auxGL8S1N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def auxGL8S1C : Fin 4 → Fin 2 → List (Fin 1) :=
  ![![[], []], ![[0], []], ![[], []], ![[0], []]]
private lemma auxGL8S1Size : Nat.card (grp auxGL8S1)=8 := by
  have h := stage auxGL8S1 auxGL8S2 auxGL8S1R (reduce (n:=8) (d:=4) (by decide))
    auxGL8S1B (by decide +kernel) auxGL8S1T (by decide +kernel)
    auxGL8S1N auxGL8S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL8S2Size] at h; exact h
private def auxGL8M7 : GroupAt 8 :=
  unit (mat 8 0 1 7 7) (mat 8 7 7 1 0) (by decide +kernel)
private def auxGL8M8 : GroupAt 8 :=
  unit (mat 8 0 7 7 0) (mat 8 0 7 7 0) (by decide +kernel)
private def auxGL8M9 : GroupAt 8 :=
  unit (mat 8 1 1 0 7) (mat 8 1 1 0 7) (by decide +kernel)
private def auxGL8S0R : Fin 6 → GroupAt 8 :=
  ![auxGL8M5, auxGL8M1, auxGL8M2, auxGL8M7, auxGL8M8, auxGL8M9]
private def auxGL8S0B : Fin 2 → List (Fin 3) :=
  ![[0], [1, 1, 1]]
private def auxGL8S0T : Fin 6 → List (Fin 3) :=
  ![[], [1], [2], [1, 1], [1, 2], [2, 1]]
private def auxGL8S0N : Fin 6 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![1, 3, 4], ![2, 5, 0], ![3, 0, 5], ![4, 2, 1], ![5, 4, 3]]
private def auxGL8S0C : Fin 6 → Fin 3 → List (Fin 2) :=
  ![![[0], [], []], ![[0], [], []], ![[0, 1], [], []], ![[0], [1], [1]], ![[0, 1], [], []],
    ![[0, 1], [1], [1]]]
private lemma auxGL8S0Size : Nat.card (grp auxGL8S0)=48 := by
  have h := stage auxGL8S0 auxGL8S1 auxGL8S0R (reduce (n:=8) (d:=2) (by decide))
    auxGL8S0B (by decide +kernel) auxGL8S0T (by decide +kernel)
    auxGL8S0N auxGL8S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL8S1Size] at h; exact h
private lemma auxGL8Bridge : grp auxGL8S0=generated 8 auxG := bridge auxG auxGL8S0
    (by decide +kernel)
private lemma auxGL8Size : Nat.card (generated 8 auxG)=48 := auxGL8Bridge ▸ auxGL8S0Size
private lemma auxGL8Index : (generated 8 auxG).index=32 := by
  have h := (generated 8 auxG).index_mul_card; rw [auxGL8Size] at h
  have a : Nat.card (GroupAt 8)=1536 := ambient2 2
  rw [a] at h; omega
private def auxGL8O0VPart0 : Array (V2 8) :=
  #[(0, 1), (6, 3), (7, 0), (7, 7), (0, 5), (3, 6), (3, 5), (5, 3), (0, 7), (6, 7), (3, 0), (3,
    3)]
private def auxGL8O0VPart1 : Array (V2 8) :=
  #[(5, 2), (5, 5), (2, 5), (1, 0), (1, 1), (7, 6), (7, 1), (1, 7), (0, 3), (5, 0), (1, 2), (2,
    1)]
private def auxGL8O0V (i : Fin 24) : V2 8 :=
  ((if i.val < 12 then auxGL8O0VPart0 else auxGL8O0VPart1)).getD (i.val%12) (0, 0)

private def auxGL8O0WPart0 : Array (List (Fin 3)) :=
  #[[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [2, 0], [2, 1], [0, 0, 0], [0, 0, 1], [0, 0, 2]]
private def auxGL8O0WPart1 : Array (List (Fin 3)) :=
  #[[0, 1, 2], [0, 2, 0], [2, 0, 1], [2, 1, 1], [2, 1, 2], [0, 0, 0, 1], [0, 0, 0, 2], [0, 0,
    2, 0], [0, 0, 2, 1], [0, 1, 2, 0], [0, 0, 0, 1, 2], [0, 0, 2, 0, 1]]
private def auxGL8O0W (i : Fin 24) : List (Fin 3) :=
  ((if i.val < 12 then auxGL8O0WPart0 else auxGL8O0WPart1)).getD (i.val%12) []

private def auxGL8O0NPart0 : Array (Fin 3 → Fin 24) :=
  #[![1, 2, 3], ![4, 5, 6], ![5, 3, 2], ![7, 8, 0], ![9, 10, 11], ![10, 7, 12], ![13, 1, 1],
    ![11, 14, 14], ![14, 15, 16], ![0, 17, 18], ![17, 11, 10], ![19, 20, 4]]
private def auxGL8O0NPart1 : Array (Fin 3 → Fin 24) :=
  #[![21, 6, 5], ![18, 4, 20], ![20, 12, 7], ![12, 16, 15], ![6, 0, 8], ![2, 19, 22], ![16, 9,
    9], ![3, 23, 23], ![23, 21, 13], ![22, 13, 21], ![15, 18, 17], ![8, 22, 19]]
private def auxGL8O0N (i : Fin 24) : Fin 3 → Fin 24 :=
  ((if i.val < 12 then auxGL8O0NPart0 else auxGL8O0NPart1)).getD (i.val%12) (fun _ => 0)

private def auxGL8O1VPart0 : Array (V2 8) :=
  #[(1, 3), (7, 3), (6, 1), (6, 5), (5, 7), (4, 7), (4, 5), (5, 6), (4, 3), (1, 6), (3, 7), (5,
    4)]
private def auxGL8O1VPart1 : Array (V2 8) :=
  #[(5, 1), (2, 7), (7, 4), (7, 5), (7, 2), (1, 4), (1, 5), (3, 1), (3, 2), (4, 1), (3, 4), (2,
    3)]
private def auxGL8O1V (i : Fin 24) : V2 8 :=
  ((if i.val < 12 then auxGL8O1VPart0 else auxGL8O1VPart1)).getD (i.val%12) (0, 0)

private def auxGL8O1WPart0 : Array (List (Fin 3)) :=
  #[[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 1], [2, 0], [2, 1], [0, 0, 0], [0, 1, 1]]
private def auxGL8O1WPart1 : Array (List (Fin 3)) :=
  #[[0, 1, 2], [0, 2, 0], [0, 2, 1], [1, 1, 1], [1, 1, 2], [2, 0, 1], [2, 0, 2], [2, 1, 1], [2,
    1, 2], [0, 0, 0, 2], [0, 2, 1, 2], [1, 1, 1, 2]]
private def auxGL8O1W (i : Fin 24) : List (Fin 3) :=
  ((if i.val < 12 then auxGL8O1WPart0 else auxGL8O1WPart1)).getD (i.val%12) []

private def auxGL8O1NPart0 : Array (Fin 3 → Fin 24) :=
  #[![1, 2, 3], ![4, 5, 6], ![5, 7, 4], ![8, 9, 0], ![10, 3, 2], ![3, 11, 12], ![13, 14, 1],
    ![11, 15, 16], ![2, 17, 18], ![17, 19, 20], ![0, 8, 21], ![9, 18, 17]]
private def auxGL8O1NPart1 : Array (Fin 3 → Fin 24) :=
  #[![15, 6, 5], ![21, 20, 19], ![20, 10, 22], ![18, 13, 23], ![14, 4, 7], ![7, 12, 11], ![19,
    21, 8], ![12, 23, 13], ![22, 0, 9], ![23, 22, 10], ![16, 1, 14], ![6, 16, 15]]
private def auxGL8O1N (i : Fin 24) : Fin 3 → Fin 24 :=
  ((if i.val < 12 then auxGL8O1NPart0 else auxGL8O1NPart1)).getD (i.val%12) (fun _ => 0)

private def auxGL8TagAtPart0 : Array (ℕ) :=
  #[48, 0, 48, 20, 48, 4, 48, 8, 15, 16, 22, 24]
private def auxGL8TagAtPart1 : Array (ℕ) :=
  #[41, 42, 33, 19, 48, 23, 48, 47, 48, 14, 48, 37]
private def auxGL8TagAtPart2 : Array (ℕ) :=
  #[10, 43, 44, 11, 46, 6, 5, 34, 48, 45, 48, 32]
private def auxGL8TagAtPart3 : Array (ℕ) :=
  #[48, 30, 48, 29, 21, 36, 12, 7, 35, 13, 31, 28]
private def auxGL8TagAtPart4 : Array (ℕ) :=
  #[48, 26, 48, 1, 48, 27, 48, 9, 2, 18, 40, 25]
private def auxGL8TagAtPart5 : Array (ℕ) :=
  #[38, 39, 17, 3]
private def auxGL8TagAt (i : Fin 64) : ℕ :=
  ((if i.val < 36 then (if i.val < 12 then auxGL8TagAtPart0 else (if i.val < 24 then
    auxGL8TagAtPart1 else auxGL8TagAtPart2)) else (if i.val < 48 then auxGL8TagAtPart3 else (if
    i.val < 60 then auxGL8TagAtPart4 else auxGL8TagAtPart5)))).getD (i.val%12) 48

private def auxGL8Tag (v : V2 8) : ℕ :=
  auxGL8TagAt ⟨v.1.val*8+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma auxGL8O0Data : orbit (grp auxGL8S0) (0, 1)=
    {v | 0≤auxGL8Tag v ∧ auxGL8Tag v<24} ∧ Nat.card (orbit (grp auxGL8S0) (0, 1))=24 := by
  have eq := orbitCert auxGL8S0 auxGL8O0V auxGL8O0W auxGL8O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp auxGL8S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 24,auxGL8Tag (auxGL8O0V i)=0+i.val := by decide +kernel
  have incl : Set.range auxGL8O0V ⊆ {v | 0≤auxGL8Tag v ∧ auxGL8Tag v<24} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ auxGL8Tag _ ∧ auxGL8Tag _ < _; rw [back]; omega
  have inj : Function.Injective auxGL8O0V := by
    intro i j h; apply Fin.ext; have z := congrArg auxGL8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range auxGL8O0V = {v | 0≤auxGL8Tag v ∧ auxGL8Tag v<24} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma auxGL8O1Data : orbit (grp auxGL8S0) (1, 3)=
    {v | 24≤auxGL8Tag v ∧ auxGL8Tag v<48} ∧ Nat.card (orbit (grp auxGL8S0) (1, 3))=24 := by
  have eq := orbitCert auxGL8S0 auxGL8O1V auxGL8O1W auxGL8O1N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp auxGL8S0) (1, 3)=_ at eq
  have back : ∀ i : Fin 24,auxGL8Tag (auxGL8O1V i)=24+i.val := by decide +kernel
  have incl : Set.range auxGL8O1V ⊆ {v | 24≤auxGL8Tag v ∧ auxGL8Tag v<48} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ auxGL8Tag _ ∧ auxGL8Tag _ < _; rw [back]; omega
  have inj : Function.Injective auxGL8O1V := by
    intro i j h; apply Fin.ext; have z := congrArg auxGL8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range auxGL8O1V = {v | 24≤auxGL8Tag v ∧ auxGL8Tag v<48} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma auxGL8Orbit : (∀ v : V2 8,primitive v ↔ v∈orbit (grp auxGL8S0) (0, 1) ∨ v∈orbit
    (grp auxGL8S0) (1, 3)) ∧ Nat.card (orbit (grp auxGL8S0) (0, 1))=24 ∧ Nat.card (orbit
      (grp auxGL8S0) (1, 3))=24 := by
  refine ⟨?_, auxGL8O0Data.2, auxGL8O1Data.2⟩
  intro v; rw [auxGL8O0Data.1, auxGL8O1Data.1]
  exact (by decide +kernel : ∀ x : V2 8,primitive x ↔ (0≤auxGL8Tag x ∧ auxGL8Tag x<24) ∨
    (24≤auxGL8Tag x ∧ auxGL8Tag x<48)) v
private def auxGL16M0 : GroupAt 16 :=
  unit (mat 16 13 2 14 11) (mat 16 9 10 6 15) (by decide +kernel)
private def auxGL16M1 : GroupAt 16 :=
  unit (mat 16 1 1 15 0) (mat 16 0 15 1 1) (by decide +kernel)
private def auxGL16M2 : GroupAt 16 :=
  unit (mat 16 1 0 7 7) (mat 16 1 0 15 7) (by decide +kernel)
private def auxGL16S0 : Fin 3 → GroupAt 16 :=
  ![auxGL16M0, auxGL16M1, auxGL16M2]
private def auxGL16M3 : GroupAt 16 :=
  unit (mat 16 1 0 8 1) (mat 16 1 0 8 1) (by decide +kernel)
private def auxGL16M4 : GroupAt 16 :=
  unit (mat 16 15 0 0 15) (mat 16 15 0 0 15) (by decide +kernel)
private def auxGL16M5 : GroupAt 16 :=
  unit (mat 16 9 8 8 9) (mat 16 9 8 8 9) (by decide +kernel)
private def auxGL16S1 : Fin 4 → GroupAt 16 :=
  ![auxGL16M0, auxGL16M3, auxGL16M4, auxGL16M5]
private def auxGL16M6 : GroupAt 16 :=
  unit (mat 16 5 0 0 5) (mat 16 13 0 0 13) (by decide +kernel)
private def auxGL16S2 : Fin 3 → GroupAt 16 :=
  ![auxGL16M3, auxGL16M5, auxGL16M6]
private def auxGL16M7 : GroupAt 16 :=
  unit (mat 16 9 0 0 9) (mat 16 9 0 0 9) (by decide +kernel)
private def auxGL16S3 : Fin 3 → GroupAt 16 :=
  ![auxGL16M3, auxGL16M5, auxGL16M7]
private def auxGL16S4 : Fin 0 → GroupAt 16 := Fin.elim0
private lemma auxGL16S4Size : Nat.card (grp auxGL16S4)=1 := emp _
private def auxGL16M8 : GroupAt 16 :=
  unit (mat 16 1 0 0 1) (mat 16 1 0 0 1) (by decide +kernel)
private def auxGL16M9 : GroupAt 16 :=
  unit (mat 16 9 8 0 9) (mat 16 9 8 0 9) (by decide +kernel)
private def auxGL16M10 : GroupAt 16 :=
  unit (mat 16 9 0 8 9) (mat 16 9 0 8 9) (by decide +kernel)
private def auxGL16M11 : GroupAt 16 :=
  unit (mat 16 1 8 8 1) (mat 16 1 8 8 1) (by decide +kernel)
private def auxGL16M12 : GroupAt 16 :=
  unit (mat 16 1 8 0 1) (mat 16 1 8 0 1) (by decide +kernel)
private def auxGL16S3R : Fin 8 → GroupAt 16 :=
  ![auxGL16M8, auxGL16M3, auxGL16M5, auxGL16M7, auxGL16M9, auxGL16M10, auxGL16M11, auxGL16M12]
private def auxGL16S3B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def auxGL16S3T : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def auxGL16S3N : Fin 8 → Fin 3 → Fin 8 :=
  ![![1, 2, 3], ![0, 4, 5], ![4, 0, 6], ![5, 6, 0], ![2, 1, 7], ![3, 7, 1], ![7, 3, 2], ![6, 5,
    4]]
private def auxGL16S3C : Fin 8 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []],
    ![[], [], []], ![[], [], []]]
private lemma auxGL16S3Size : Nat.card (grp auxGL16S3)=8 := by
  have h := stage auxGL16S3 auxGL16S4 auxGL16S3R (reduce (n:=16) (d:=16) (by decide))
    auxGL16S3B (by decide +kernel) auxGL16S3T (by decide +kernel)
    auxGL16S3N auxGL16S3C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL16S4Size] at h; exact h
private def auxGL16S2R : Fin 2 → GroupAt 16 :=
  ![auxGL16M8, auxGL16M6]
private def auxGL16S2B : Fin 3 → List (Fin 3) :=
  ![[0], [1], [2, 2]]
private def auxGL16S2T : Fin 2 → List (Fin 3) :=
  ![[], [2]]
private def auxGL16S2N : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 0, 1], ![1, 1, 0]]
private def auxGL16S2C : Fin 2 → Fin 3 → List (Fin 3) :=
  ![![[0], [1], []], ![[0], [1], [2]]]
private lemma auxGL16S2Size : Nat.card (grp auxGL16S2)=16 := by
  have h := stage auxGL16S2 auxGL16S3 auxGL16S2R (reduce (n:=16) (d:=8) (by decide))
    auxGL16S2B (by decide +kernel) auxGL16S2T (by decide +kernel)
    auxGL16S2N auxGL16S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL16S3Size] at h; exact h
private def auxGL16M13 : GroupAt 16 :=
  unit (mat 16 3 14 2 5) (mat 16 7 6 10 1) (by decide +kernel)
private def auxGL16S1R : Fin 4 → GroupAt 16 :=
  ![auxGL16M8, auxGL16M0, auxGL16M4, auxGL16M13]
private def auxGL16S1B : Fin 3 → List (Fin 4) :=
  ![[1], [3], [0, 0]]
private def auxGL16S1T : Fin 4 → List (Fin 4) :=
  ![[], [0], [2], [0, 2]]
private def auxGL16S1N : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 0, 2, 0], ![0, 1, 3, 1], ![3, 2, 0, 2], ![2, 3, 1, 3]]
private def auxGL16S1C : Fin 4 → Fin 4 → List (Fin 3) :=
  ![![[], [0], [], [1]], ![[2], [0], [], [1]], ![[], [0], [], [1]], ![[2], [0], [], [1]]]
private lemma auxGL16S1Size : Nat.card (grp auxGL16S1)=64 := by
  have h := stage auxGL16S1 auxGL16S2 auxGL16S1R (reduce (n:=16) (d:=4) (by decide))
    auxGL16S1B (by decide +kernel) auxGL16S1T (by decide +kernel)
    auxGL16S1N auxGL16S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL16S2Size] at h; exact h
private def auxGL16M14 : GroupAt 16 :=
  unit (mat 16 0 1 15 15) (mat 16 15 15 1 0) (by decide +kernel)
private def auxGL16M15 : GroupAt 16 :=
  unit (mat 16 8 7 15 0) (mat 16 0 15 7 8) (by decide +kernel)
private def auxGL16M16 : GroupAt 16 :=
  unit (mat 16 1 1 0 7) (mat 16 1 9 0 7) (by decide +kernel)
private def auxGL16S0R : Fin 6 → GroupAt 16 :=
  ![auxGL16M8, auxGL16M1, auxGL16M2, auxGL16M14, auxGL16M15, auxGL16M16]
private def auxGL16S0B : Fin 4 → List (Fin 3) :=
  ![[0], [2, 2], [1, 1, 1], [1, 2, 1, 2]]
private def auxGL16S0T : Fin 6 → List (Fin 3) :=
  ![[], [1], [2], [1, 1], [1, 2], [2, 1]]
private def auxGL16S0N : Fin 6 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![1, 3, 4], ![2, 5, 0], ![3, 0, 5], ![4, 2, 1], ![5, 4, 3]]
private def auxGL16S0C : Fin 6 → Fin 3 → List (Fin 4) :=
  ![![[0], [], []], ![[0], [], []], ![[0, 0, 0, 0, 0, 2], [], [1]], ![[0], [2], [0, 0, 0, 0, 1,
    2]], ![[0, 0, 0, 0, 0, 2], [1, 3], [0, 0, 0, 0, 1, 3]], ![[0, 0, 0, 0, 0, 2], [1, 2, 3],
    [0, 0, 0, 0, 1, 2, 3]]]
private lemma auxGL16S0Size : Nat.card (grp auxGL16S0)=384 := by
  have h := stage auxGL16S0 auxGL16S1 auxGL16S0R (reduce (n:=16) (d:=2) (by decide))
    auxGL16S0B (by decide +kernel) auxGL16S0T (by decide +kernel)
    auxGL16S0N auxGL16S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [auxGL16S1Size] at h; exact h
private lemma auxGL16Bridge : grp auxGL16S0=generated 16 auxG := bridge auxG auxGL16S0
    (by decide +kernel)
private lemma auxGL16Size : Nat.card (generated 16 auxG)=384 := auxGL16Bridge ▸ auxGL16S0Size
-- Decimal normalization of the ambient order and finite index.
set_option maxRecDepth 4096 in
private lemma auxGL16Index : (generated 16 auxG).index=64 := by
  have h := (generated 16 auxG).index_mul_card; rw [auxGL16Size] at h
  have a : Nat.card (GroupAt 16)=24576 := ambient2 3
  rw [a] at h; omega
/-- Exact finite orders, indices and primitive-point orbits for these generators. -/
public def MainData : Prop :=
    Nat.card (generated 2 mainG)=6 ∧ (generated 2 mainG).index=1 ∧
    ((∀ v : V2 2,primitive v ↔ v∈orbit (generated 2 mainG) (0, 1)) ∧ Nat.card (orbit
      (generated 2 mainG) (0, 1))=3) ∧
    Nat.card (generated 4 mainG)=24 ∧ (generated 4 mainG).index=4 ∧
    ((∀ v : V2 4,primitive v ↔ v∈orbit (generated 4 mainG) (0, 1)) ∧ Nat.card (orbit
      (generated 4 mainG) (0, 1))=12) ∧
    Nat.card (generated 8 mainG)=192 ∧ (generated 8 mainG).index=8 ∧
    ((∀ v : V2 8,primitive v ↔ v∈orbit (generated 8 mainG) (0, 1)) ∧ Nat.card (orbit
      (generated 8 mainG) (0, 1))=48) ∧
    Nat.card (generated 16 mainG)=1536 ∧ (generated 16 mainG).index=16 ∧
    ((∀ v : V2 16,primitive v ↔ v∈orbit (generated 16 mainG) (0, 1)) ∧ Nat.card (orbit
      (generated 16 mainG) (0, 1))=192)
private lemma MainDataProof : MainData := by
  exact ⟨mainGL2Size,
    mainGL2Index,
    (by rw [←mainGL2Bridge]; exact mainGL2Orbit),
    mainGL4Size,
    mainGL4Index,
    (by rw [←mainGL4Bridge]; exact mainGL4Orbit),
    mainGL8Size,
    mainGL8Index,
    (by rw [←mainGL8Bridge]; exact mainGL8Orbit),
    mainGL16Size,
    mainGL16Index,
    (by rw [←mainGL16Bridge]; exact mainGL16Orbit)⟩
/-- Exact finite orders, indices and primitive-point orbits for these generators. -/
public def AuxData : Prop :=
    Nat.card (generated 2 auxG)=6 ∧ (generated 2 auxG).index=1 ∧
    Nat.card (generated 4 auxG)=24 ∧ (generated 4 auxG).index=4 ∧
    Nat.card (generated 8 auxG)=48 ∧ (generated 8 auxG).index=32 ∧
    ((∀ v : V2 8,primitive v ↔ v∈orbit (generated 8 auxG) (0, 1) ∨ v∈orbit (generated 8 auxG)
      (1, 3)) ∧ Nat.card (orbit (generated 8 auxG) (0, 1))=24 ∧ Nat.card (orbit
        (generated 8 auxG) (1, 3))=24) ∧
    Nat.card (generated 16 auxG)=384 ∧ (generated 16 auxG).index=64
private lemma AuxDataProof : AuxData := by
  exact ⟨auxGL2Size,
    auxGL2Index,
    auxGL4Size,
    auxGL4Index,
    auxGL8Size,
    auxGL8Index,
    (by rw [←auxGL8Bridge]; exact auxGL8Orbit),
    auxGL16Size,
    auxGL16Index⟩
private lemma auxGInmainGL2 : generated 2 auxG ≤ generated 2 mainG := by
  rw [←mainGL2Bridge,←auxGL2Bridge]
  apply subgroup_in mainGL2S0 auxGL2S0 (![[], [3], [3, 1]])
  decide +kernel
private lemma auxGInmainGL4 : generated 4 auxG ≤ generated 4 mainG := by
  rw [←mainGL4Bridge,←auxGL4Bridge]
  apply subgroup_in mainGL4S0 auxGL4S0 (![[0, 2], [0, 3], [3, 1]])
  decide +kernel
private lemma auxGInmainGL8 : generated 8 auxG ≤ generated 8 mainG := by
  rw [←mainGL8Bridge,←auxGL8Bridge]
  apply subgroup_in mainGL8S0 auxGL8S0 (![[0, 2], [1, 3, 0, 3, 1], [0, 2, 3, 1, 2]])
  decide +kernel
private lemma auxGInmainGL16 : generated 16 auxG ≤ generated 16 mainG := by
  rw [←mainGL16Bridge,←auxGL16Bridge]
  apply subgroup_in mainGL16S0 auxGL16S0 (![[2, 0], [0, 3, 0, 3, 0, 3, 3], [2, 0, 3, 1, 2]])
  decide +kernel

/-- An affine parameter or the point at infinity on the rational projective line. -/
public abbrev Line := Option ℚ
/-- The two conic coordinates on the rational parameter line. -/
public def xy : Line → ℚ×ℚ
  | none => (3,3)
  | some t => (3*(t^2+2*t-1)/(t^2+1),3*(t^2-2*t-1)/(t^2+1))
private lemma conic (t : Line) : (xy t).1^2+(xy t).2^2=18 := by
  cases t with
  | none => decide +kernel
  | some t =>
    change (3*_/(t^2+1))^2+(3*_/(t^2+1))^2=18
    field_simp [show t^2+1≠0 by positivity]; ring
private def back (u g : ℚ) : Line := if u+g=6 then none else some ((u-g)/(6-u-g))
private lemma backXY (t : Line) : back (xy t).1 (xy t).2=t := by
  cases t with
  | none => decide +kernel
  | some t =>
    let q := t^2+1; have nz : q≠0 := by dsimp [q]; positivity
    have e : 3*(t^2+2*t-1)/q+3*(t^2-2*t-1)/q≠6 := by
      intro h; field_simp [nz] at h; dsimp [q] at h; linarith
    change (if 3*(t^2+2*t-1)/q+3*(t^2-2*t-1)/q=6 then none else some _) = some t
    rw [ite_eq_right e,Option.some.injEq]
    change (3*(t^2+2*t-1)/q-3*(t^2-2*t-1)/q)/(6-3*(t^2+2*t-1)/q-3*(t^2-2*t-1)/q)=t
    apply (div_eq_iff (by intro h; apply e; linarith)).mpr; field_simp [nz]; dsimp [q]; ring
private lemma xyBack (u g : ℚ) (eq : u ^ 2 + g ^ 2 = 18) : xy (back u g) = (u, g) := by
  by_cases e : u+g=6
  · have h : (u-g)^2=0 := by linear_combination 2*eq-(u+g+6)*e
    have v := sq_eq_zero_iff.mp h; have u3 : u=3 := by linarith
    have g3 : g=3 := by linarith
    subst u; subst g; decide +kernel
  · have nz : 6-u-g≠0 := by intro h; apply e; linarith
    let t := (u-g)/(6-u-g); have hd : t^2+1≠0 := by positivity
    rw [back,ite_eq_right e]; apply Prod.ext
    · change 3*(t^2+2*t-1)/(t^2+1)=u; apply (div_eq_iff hd).mpr
      dsimp [t]; field_simp [nz]; linear_combination (6-2*u)*eq
    · change 3*(t^2-2*t-1)/(t^2+1)=g; apply (div_eq_iff hd).mpr
      dsimp [t]; field_simp [nz]; linear_combination (6-2*g)*eq
/-- The involution exchanges the two signs over a fixed value of the first coordinate. -/
public def deck (t : Line) := back (xy t).1 (-(xy t).2)
private lemma flip (t : Line) : xy (deck t)=((xy t).1,-(xy t).2) := xyBack _ _
    (by simpa only [neg_sq] using conic t)
private lemma invol : Function.Involutive deck := by
  intro t; unfold deck; rw [xyBack _ _ (by simpa only [neg_sq] using conic t)]; simpa using backXY t
private lemma formula (t : ℚ) (h : t ≠ 1) : deck (some t) = some ((t + 1) / (t - 1)) := by
  apply (Function.LeftInverse.injective (g:=fun z : ℚ×ℚ => back z.1 z.2) backXY); rw [flip]
  have dd : ((t+1)/(t-1))^2+1≠0 := by positivity
  have nz : t^2+1≠0 := by positivity
  apply Prod.ext <;> dsimp [xy] <;> field_simp [dd,nz,sub_ne_zero.mpr h] <;> ring
private lemma fibers (t s : Line) : (xy t).1=(xy s).1 ↔ t=s ∨ t=deck s := by
  constructor
  · intro h; have e : (xy t).2^2=(xy s).2^2 := by
      have v := conic t; rw [h] at v; linear_combination v-conic s
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with v|v
    · left; apply (Function.LeftInverse.injective (g:=fun z : ℚ×ℚ => back z.1 z.2) backXY)
      exact Prod.ext h v
    · right; apply (Function.LeftInverse.injective (g:=fun z : ℚ×ℚ => back z.1 z.2) backXY)
      rw [flip]; exact Prod.ext h v
  · rintro (rfl|rfl)
    · rfl
    · rw [flip]
private lemma iffSquare (u : ℚ) : (∃ t : Line,(xy t).1=u) ↔ IsSquare (18-u^2) := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨(xy t).2,by linear_combination -(conic t)⟩
  · rintro ⟨g,e⟩; exact ⟨back u g,congrArg Prod.fst (xyBack _ _ (by linear_combination -e))⟩
private lemma noBranch (t : Line) : deck t≠t := by
  intro eq; have f := congrArg Prod.snd (flip t); rw [eq] at f
  have z : (xy t).2=0 := by change (xy t).2= -(xy t).2 at f; linarith
  have e := conic t; rw [z,zero_pow (by decide : 2≠0),add_zero] at e
  have v : IsSquare (18:ℚ) := ⟨(xy t).1,by linear_combination -e⟩
  exact (by decide +kernel : ¬IsSquare (18:ℚ).num) (Rat.isSquare_iff.mp v).1
/-- The specialization y²=x³−x²−3x+7. -/
@[expose] public def curve : WeierstrassCurve ℚ := ⟨0,-1,0,-3,7⟩
private lemma rel {n : ℕ} (m k : ℕ) (h : generated n auxG ≤ generated n mainG)
    (a : (generated n mainG).index = m) (b : (generated n auxG).index = k * m) (mp : 0 < m) :
    (generated n auxG).relIndex (generated n mainG)=k := by
  have eq := Subgroup.relIndex_mul_index h; rw [a,b] at eq; exact Nat.eq_of_mul_eq_mul_right mp eq
end MinusThreeTwenty
open MinusThreeTwenty

/-- **Two rational lifts of minus three and the finite images at j equal to minus 320.**
The covering from X57 to X22 is u=3(t²+2t−1)/(t²+1), with g=3(t²−2t−1)/(t²+1) and
u²+g²=18. Its involution t↦(t+1)/(t−1) exchanges 1 and infinity. A rational u lifts
exactly when 18−u² is a rational square, with two distinct lifts. Above −3 the parameters
are 0 and −1. The elliptic specialization y²=x³−x²−3x+7 has c₄=160, Δ=−12800 and j=−320.

The classified generators of its image at 16 are
$\begin{pmatrix}11&4\\8&3\end{pmatrix}$, $\begin{pmatrix}15&11\\0&1\end{pmatrix}$,
$\begin{pmatrix}7&2\\2&1\end{pmatrix}$ and $\begin{pmatrix}15&15\\1&0\end{pmatrix}$.
At 2,4,8,16 the orders are 6,24,192,1536, the indices 1,4,8,16, and primitive orbits
have respective lengths 3,12,48,192. Each primitive locus is a single orbit. For the
auxiliary subgroup generated by $\begin{pmatrix}13&2\\14&11\end{pmatrix}$,
$\begin{pmatrix}1&1\\15&0\end{pmatrix}$ and $\begin{pmatrix}1&0\\7&7\end{pmatrix}$,
the relative indices are 1,1,4,4, with two primitive orbits of length 24 at level 8.

Source: J. Rouse and D. Zureick-Brown, *Elliptic curves over Q and 2-adic images of Galois*,
[Example 4.3, pp. 12–13](https://arxiv.org/pdf/1402.5997#page=12), gives the modular
map and the image identification. The finite subgroup and orbit comparisons are derived here. -/
public theorem two_rational_lifts_of_minus_three_and_the_finite_images_at_j_minus_320 :
    MainData ∧ AuxData ∧ (generated 2 auxG).relIndex (generated 2 mainG)=1 ∧
    (generated 4 auxG).relIndex (generated 4 mainG)=1 ∧
    (generated 8 auxG).relIndex (generated 8 mainG)=4 ∧
    (generated 16 auxG).relIndex (generated 16 mainG)=4 ∧
    Function.Involutive deck ∧ (∀ t,deck t≠t) ∧ (∀ t s,(xy t).1=(xy s).1 ↔ t=s ∨ t=deck s) ∧
    (∀ u : ℚ,(∃ t : Line,(xy t).1=u) ↔ IsSquare (18-u^2)) ∧
    (∀ t : ℚ,t≠1 → deck (some t)=some ((t+1)/(t-1))) ∧ deck (some 1)=none ∧
    (∀ t : Line,(xy t).1= -3 ↔ t=some 0 ∨ t=some (-1)) ∧ curve.c₄=160 ∧
    curve.Δ= -12800 ∧ curve.c₄^3/curve.Δ= -320 := by
  refine ⟨MainDataProof,AuxDataProof,?_,?_,?_,?_,invol,noBranch,fibers,iffSquare,formula,
    by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact rel 1 1 auxGInmainGL2 mainGL2Index auxGL2Index (by decide)
  · exact rel 4 1 auxGInmainGL4 mainGL4Index auxGL4Index (by decide)
  · exact rel 8 4 auxGInmainGL8 mainGL8Index auxGL8Index (by decide)
  · exact rel 16 4 auxGInmainGL16 mainGL16Index auxGL16Index (by decide)
  · intro t
    simpa only [show (xy (some 0)).1= -3 by decide +kernel,show deck (some 0)=some
      (-1) by decide +kernel] using fibers t (some 0)
end MetaMathlibExt
