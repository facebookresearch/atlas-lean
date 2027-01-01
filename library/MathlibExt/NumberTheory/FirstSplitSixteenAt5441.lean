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
public import MathlibExt.NumberTheory.RationalTorsionReduction
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FirstSplit
open Matrix
public abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)
public abbrev GroupAt (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)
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
/-- A point of exact order n for n=2^k with k≥1. -/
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
@[expose] public def h556 : List Entries :=
  [(7, 0, 0, 3), (3, 5, 14, 7), (7, 7, 2, 1)]
private def h556L2M0 : GroupAt 2 :=
  unit (mat 2 1 0 0 1) (mat 2 1 0 0 1) (by decide +kernel)
private def h556L2M1 : GroupAt 2 :=
  unit (mat 2 1 1 0 1) (mat 2 1 1 0 1) (by decide +kernel)
private def h556L2S0 : Fin 3 → GroupAt 2 :=
  ![h556L2M0, h556L2M1, h556L2M1]
private def h556L2S1 : Fin 0 → GroupAt 2 := Fin.elim0
private lemma h556L2S1Size : Nat.card (grp h556L2S1)=1 := emp _
private def h556L2S0R : Fin 2 → GroupAt 2 :=
  ![h556L2M0, h556L2M1]
private def h556L2S0B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def h556L2S0T : Fin 2 → List (Fin 3) :=
  ![[], [1]]
private def h556L2S0N : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![1, 0, 0]]
private def h556L2S0C : Fin 2 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []]]
private lemma h556L2S0Size : Nat.card (grp h556L2S0)=2 := by
  have h := stage h556L2S0 h556L2S1 h556L2S0R (reduce (n:=2) (d:=2) (by decide))
    h556L2S0B (by decide +kernel) h556L2S0T (by decide +kernel)
    h556L2S0N h556L2S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L2S1Size] at h; exact h
private lemma h556L2Bridge : grp h556L2S0=generated 2 h556 := bridge h556 h556L2S0
    (by decide +kernel)
private lemma h556L2Size : Nat.card (generated 2 h556)=2 := h556L2Bridge ▸ h556L2S0Size
private lemma h556L2Index : (generated 2 h556).index=3 := by
  have h := (generated 2 h556).index_mul_card; rw [h556L2Size] at h
  have a : Nat.card (GroupAt 2)=6 := ambient2 0
  rw [a] at h; exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def h556L4M0 : GroupAt 4 :=
  unit (mat 4 3 0 0 3) (mat 4 3 0 0 3) (by decide +kernel)
private def h556L4M1 : GroupAt 4 :=
  unit (mat 4 3 1 2 3) (mat 4 1 1 2 1) (by decide +kernel)
private def h556L4M2 : GroupAt 4 :=
  unit (mat 4 3 3 2 1) (mat 4 1 1 2 3) (by decide +kernel)
private def h556L4S0 : Fin 3 → GroupAt 4 :=
  ![h556L4M0, h556L4M1, h556L4M2]
private def h556L4M3 : GroupAt 4 :=
  unit (mat 4 3 2 0 3) (mat 4 3 2 0 3) (by decide +kernel)
private def h556L4M4 : GroupAt 4 :=
  unit (mat 4 3 2 0 1) (mat 4 3 2 0 1) (by decide +kernel)
private def h556L4S1 : Fin 3 → GroupAt 4 :=
  ![h556L4M0, h556L4M3, h556L4M4]
private def h556L4S2 : Fin 0 → GroupAt 4 := Fin.elim0
private lemma h556L4S2Size : Nat.card (grp h556L4S2)=1 := emp _
private def h556L4M5 : GroupAt 4 :=
  unit (mat 4 1 0 0 1) (mat 4 1 0 0 1) (by decide +kernel)
private def h556L4M6 : GroupAt 4 :=
  unit (mat 4 1 2 0 1) (mat 4 1 2 0 1) (by decide +kernel)
private def h556L4M7 : GroupAt 4 :=
  unit (mat 4 1 2 0 3) (mat 4 1 2 0 3) (by decide +kernel)
private def h556L4M8 : GroupAt 4 :=
  unit (mat 4 1 0 0 3) (mat 4 1 0 0 3) (by decide +kernel)
private def h556L4M9 : GroupAt 4 :=
  unit (mat 4 3 0 0 1) (mat 4 3 0 0 1) (by decide +kernel)
private def h556L4S1R : Fin 8 → GroupAt 4 :=
  ![h556L4M5, h556L4M0, h556L4M3, h556L4M4, h556L4M6, h556L4M7, h556L4M8, h556L4M9]
private def h556L4S1B : Fin 0 → List (Fin 3) :=
  Fin.elim0
private def h556L4S1T : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def h556L4S1N : Fin 8 → Fin 3 → Fin 8 :=
  ![![1, 2, 3], ![0, 4, 5], ![4, 0, 6], ![5, 6, 0], ![2, 1, 7], ![3, 7, 1], ![7, 3, 2], ![6, 5,
    4]]
private def h556L4S1C : Fin 8 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []],
    ![[], [], []], ![[], [], []]]
private lemma h556L4S1Size : Nat.card (grp h556L4S1)=8 := by
  have h := stage h556L4S1 h556L4S2 h556L4S1R (reduce (n:=4) (d:=4) (by decide))
    h556L4S1B (by decide +kernel) h556L4S1T (by decide +kernel)
    h556L4S1N h556L4S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L4S2Size] at h; exact h
private def h556L4S0R : Fin 2 → GroupAt 4 :=
  ![h556L4M5, h556L4M1]
private def h556L4S0B : Fin 3 → List (Fin 3) :=
  ![[0], [1, 1], [1, 2]]
private def h556L4S0T : Fin 2 → List (Fin 3) :=
  ![[], [1]]
private def h556L4S0N : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![1, 0, 0]]
private def h556L4S0C : Fin 2 → Fin 3 → List (Fin 3) :=
  ![![[0], [], [0, 2]], ![[0], [1], [2]]]
private lemma h556L4S0Size : Nat.card (grp h556L4S0)=16 := by
  have h := stage h556L4S0 h556L4S1 h556L4S0R (reduce (n:=4) (d:=2) (by decide))
    h556L4S0B (by decide +kernel) h556L4S0T (by decide +kernel)
    h556L4S0N h556L4S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L4S1Size] at h; exact h
private lemma h556L4Bridge : grp h556L4S0=generated 4 h556 := bridge h556 h556L4S0
    (by decide +kernel)
private lemma h556L4Size : Nat.card (generated 4 h556)=16 := h556L4Bridge ▸ h556L4S0Size
private lemma h556L4Index : (generated 4 h556).index=6 := by
  have h := (generated 4 h556).index_mul_card; rw [h556L4Size] at h
  have a : Nat.card (GroupAt 4)=96 := ambient2 1
  rw [a] at h; exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def h556L8M0 : GroupAt 8 :=
  unit (mat 8 7 0 0 3) (mat 8 7 0 0 3) (by decide +kernel)
private def h556L8M1 : GroupAt 8 :=
  unit (mat 8 3 5 6 7) (mat 8 1 5 6 5) (by decide +kernel)
private def h556L8M2 : GroupAt 8 :=
  unit (mat 8 7 7 2 1) (mat 8 1 1 6 7) (by decide +kernel)
private def h556L8S0 : Fin 3 → GroupAt 8 :=
  ![h556L8M0, h556L8M1, h556L8M2]
private def h556L8M3 : GroupAt 8 :=
  unit (mat 8 7 2 4 7) (mat 8 7 6 4 7) (by decide +kernel)
private def h556L8M4 : GroupAt 8 :=
  unit (mat 8 7 2 0 1) (mat 8 7 2 0 1) (by decide +kernel)
private def h556L8M5 : GroupAt 8 :=
  unit (mat 8 7 4 4 1) (mat 8 7 4 4 1) (by decide +kernel)
private def h556L8S1 : Fin 4 → GroupAt 8 :=
  ![h556L8M0, h556L8M3, h556L8M4, h556L8M5]
private def h556L8M6 : GroupAt 8 :=
  unit (mat 8 1 4 0 1) (mat 8 1 4 0 1) (by decide +kernel)
private def h556L8M7 : GroupAt 8 :=
  unit (mat 8 1 4 0 5) (mat 8 1 4 0 5) (by decide +kernel)
private def h556L8S2 : Fin 2 → GroupAt 8 :=
  ![h556L8M6, h556L8M7]
private def h556L8S3 : Fin 0 → GroupAt 8 := Fin.elim0
private lemma h556L8S3Size : Nat.card (grp h556L8S3)=1 := emp _
private def h556L8M8 : GroupAt 8 :=
  unit (mat 8 1 0 0 1) (mat 8 1 0 0 1) (by decide +kernel)
private def h556L8M9 : GroupAt 8 :=
  unit (mat 8 1 0 0 5) (mat 8 1 0 0 5) (by decide +kernel)
private def h556L8S2R : Fin 4 → GroupAt 8 :=
  ![h556L8M8, h556L8M6, h556L8M7, h556L8M9]
private def h556L8S2B : Fin 0 → List (Fin 2) :=
  Fin.elim0
private def h556L8S2T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def h556L8S2N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def h556L8S2C : Fin 4 → Fin 2 → List (Fin 0) :=
  ![![[], []], ![[], []], ![[], []], ![[], []]]
private lemma h556L8S2Size : Nat.card (grp h556L8S2)=4 := by
  have h := stage h556L8S2 h556L8S3 h556L8S2R (reduce (n:=8) (d:=8) (by decide))
    h556L8S2B (by decide +kernel) h556L8S2T (by decide +kernel)
    h556L8S2N h556L8S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L8S3Size] at h; exact h
private def h556L8M10 : GroupAt 8 :=
  unit (mat 8 1 6 4 5) (mat 8 1 2 4 5) (by decide +kernel)
private def h556L8M11 : GroupAt 8 :=
  unit (mat 8 1 6 0 3) (mat 8 1 6 0 3) (by decide +kernel)
private def h556L8M12 : GroupAt 8 :=
  unit (mat 8 1 4 4 3) (mat 8 1 4 4 3) (by decide +kernel)
private def h556L8S1R : Fin 8 → GroupAt 8 :=
  ![h556L8M8, h556L8M0, h556L8M3, h556L8M4, h556L8M5, h556L8M10, h556L8M11, h556L8M12]
private def h556L8S1B : Fin 2 → List (Fin 4) :=
  ![[1, 1], [0, 1, 2, 3]]
private def h556L8S1T : Fin 8 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0, 1], [0, 2], [0, 3]]
private def h556L8S1N : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 2, 3, 4], ![0, 5, 6, 7], ![5, 0, 7, 6], ![6, 7, 0, 5], ![7, 6, 5, 0], ![2, 1, 4, 3],
    ![3, 4, 1, 2], ![4, 3, 2, 1]]
private def h556L8S1C : Fin 8 → Fin 4 → List (Fin 2) :=
  ![![[], [], [], []], ![[], [], [], []], ![[], [0], [1], [0, 1]], ![[], [0, 1], [], [0, 1]],
    ![[], [1], [1], []], ![[], [0], [1], [0, 1]], ![[], [0, 1], [], [0, 1]], ![[], [1], [1],
    []]]
private lemma h556L8S1Size : Nat.card (grp h556L8S1)=32 := by
  have h := stage h556L8S1 h556L8S2 h556L8S1R (reduce (n:=8) (d:=4) (by decide))
    h556L8S1B (by decide +kernel) h556L8S1T (by decide +kernel)
    h556L8S1N h556L8S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L8S2Size] at h; exact h
private def h556L8S0R : Fin 2 → GroupAt 8 :=
  ![h556L8M8, h556L8M1]
private def h556L8S0B : Fin 4 → List (Fin 3) :=
  ![[0], [1, 1], [1, 2], [2, 1]]
private def h556L8S0T : Fin 2 → List (Fin 3) :=
  ![[], [1]]
private def h556L8S0N : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![1, 0, 0]]
private def h556L8S0C : Fin 2 → Fin 3 → List (Fin 4) :=
  ![![[0], [], [1, 3]], ![[0, 1, 1], [1], [2]]]
private lemma h556L8S0Size : Nat.card (grp h556L8S0)=64 := by
  have h := stage h556L8S0 h556L8S1 h556L8S0R (reduce (n:=8) (d:=2) (by decide))
    h556L8S0B (by decide +kernel) h556L8S0T (by decide +kernel)
    h556L8S0N h556L8S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L8S1Size] at h; exact h
private lemma h556L8Bridge : grp h556L8S0=generated 8 h556 := bridge h556 h556L8S0
    (by decide +kernel)
private lemma h556L8Size : Nat.card (generated 8 h556)=64 := h556L8Bridge ▸ h556L8S0Size
private lemma h556L8Index : (generated 8 h556).index=24 := by
  have h := (generated 8 h556).index_mul_card; rw [h556L8Size] at h
  have a : Nat.card (GroupAt 8)=1536 := ambient2 2
  rw [a] at h; exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def h556L8O0VPart0 : Array (V2 8) :=
  #[(0, 1), (0, 3), (6, 7), (2, 1), (2, 5), (6, 3), (4, 7), (4, 1), (0, 7), (4, 5), (4, 3), (0,
    5)]
private def h556L8O0VPart1 : Array (V2 8) :=
  #[(6, 5), (2, 3), (2, 7), (6, 1)]
private def h556L8O0V (i : Fin 16) : V2 8 :=
  ((if i.val < 12 then h556L8O0VPart0 else h556L8O0VPart1)).getD (i.val%12) (0, 0)

private def h556L8O0WPart0 : Array (List (Fin 3)) :=
  #[[], [0], [1], [2], [0, 1], [0, 2], [1, 1], [2, 1], [2, 2], [0, 1, 1], [0, 2, 1], [0, 2, 2]]
private def h556L8O0WPart1 : Array (List (Fin 3)) :=
  #[[1, 1, 1], [1, 1, 2], [0, 1, 1, 1], [0, 1, 1, 2]]
private def h556L8O0W (i : Fin 16) : List (Fin 3) :=
  ((if i.val < 12 then h556L8O0WPart0 else h556L8O0WPart1)).getD (i.val%12) []

private def h556L8O0NPart0 : Array (Fin 3 → Fin 16) :=
  #[![1, 2, 3], ![0, 4, 5], ![4, 6, 0], ![5, 7, 8], ![2, 9, 1], ![3, 10, 11], ![9, 12, 13],
    ![10, 13, 12], ![11, 3, 2], ![6, 14, 15], ![7, 15, 14], ![8, 5, 4]]
private def h556L8O0NPart1 : Array (Fin 3 → Fin 16) :=
  #[![14, 0, 6], ![15, 8, 7], ![12, 1, 9], ![13, 11, 10]]
private def h556L8O0N (i : Fin 16) : Fin 3 → Fin 16 :=
  ((if i.val < 12 then h556L8O0NPart0 else h556L8O0NPart1)).getD (i.val%12) (fun _ => 0)

private def h556L8O1VPart0 : Array (V2 8) :=
  #[(1, 0), (7, 0), (3, 5), (7, 7), (5, 3), (1, 1), (5, 7), (7, 2), (1, 5), (7, 4), (3, 1), (1,
    6)]
private def h556L8O1VPart1 : Array (V2 8) :=
  #[(7, 3), (1, 4), (1, 2), (7, 6)]
private def h556L8O1V (i : Fin 16) : V2 8 :=
  ((if i.val < 12 then h556L8O1VPart0 else h556L8O1VPart1)).getD (i.val%12) (0, 0)

private def h556L8O1WPart0 : Array (List (Fin 3)) :=
  #[[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0], [2, 1], [0, 1, 0], [0, 1, 1]]
private def h556L8O1WPart1 : Array (List (Fin 3)) :=
  #[[0, 2, 0], [0, 2, 1], [1, 0, 1], [0, 1, 0, 1]]
private def h556L8O1W (i : Fin 16) : List (Fin 3) :=
  ((if i.val < 12 then h556L8O1WPart0 else h556L8O1WPart1)).getD (i.val%12) []

private def h556L8O1NPart0 : Array (Fin 3 → Fin 16) :=
  #[![1, 2, 3], ![0, 4, 5], ![6, 7, 7], ![8, 9, 1], ![10, 11, 11], ![12, 13, 0], ![2, 14, 14],
    ![11, 5, 4], ![3, 0, 13], ![13, 6, 8], ![4, 15, 15], ![7, 3, 2]]
private def h556L8O1NPart1 : Array (Fin 3 → Fin 16) :=
  #[![5, 1, 9], ![9, 10, 12], ![15, 12, 10], ![14, 8, 6]]
private def h556L8O1N (i : Fin 16) : Fin 3 → Fin 16 :=
  ((if i.val < 12 then h556L8O1NPart0 else h556L8O1NPart1)).getD (i.val%12) (fun _ => 0)

private def h556L8O2VPart0 : Array (V2 8) :=
  #[(1, 3), (7, 1), (5, 2), (3, 2), (3, 6), (3, 7), (7, 5), (5, 6), (5, 5), (1, 7), (5, 1), (3,
    0)]
private def h556L8O2VPart1 : Array (V2 8) :=
  #[(3, 4), (3, 3), (5, 4), (5, 0)]
private def h556L8O2V (i : Fin 16) : V2 8 :=
  ((if i.val < 12 then h556L8O2VPart0 else h556L8O2VPart1)).getD (i.val%12) (0, 0)

private def h556L8O2WPart0 : Array (List (Fin 3)) :=
  #[[], [0], [1], [0, 1], [1, 0], [1, 1], [1, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [1, 0, 1],
    [1, 1, 1]]
private def h556L8O2WPart1 : Array (List (Fin 3)) :=
  #[[1, 1, 2], [0, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 2]]
private def h556L8O2W (i : Fin 16) : List (Fin 3) :=
  ((if i.val < 12 then h556L8O2WPart0 else h556L8O2WPart1)).getD (i.val%12) []

private def h556L8O2NPart0 : Array (Fin 3 → Fin 16) :=
  #[![1, 2, 2], ![0, 3, 3], ![4, 5, 6], ![7, 8, 9], ![2, 10, 0], ![8, 11, 12], ![9, 4, 4], ![3,
    13, 1], ![5, 14, 15], ![6, 7, 7], ![13, 15, 14], ![15, 9, 8]]
private def h556L8O2NPart1 : Array (Fin 3 → Fin 16) :=
  #[![14, 0, 10], ![10, 12, 11], ![12, 6, 5], ![11, 1, 13]]
private def h556L8O2N (i : Fin 16) : Fin 3 → Fin 16 :=
  ((if i.val < 12 then h556L8O2NPart0 else h556L8O2NPart1)).getD (i.val%12) (fun _ => 0)

private def h556L8TagAtPart0 : Array (ℕ) :=
  #[48, 0, 48, 1, 48, 11, 48, 8, 16, 21, 30, 32]
private def h556L8TagAtPart1 : Array (ℕ) :=
  #[29, 24, 27, 41, 48, 3, 48, 13, 48, 4, 48, 14]
private def h556L8TagAtPart2 : Array (ℕ) :=
  #[43, 26, 35, 45, 44, 18, 36, 37, 48, 7, 48, 10]
private def h556L8TagAtPart3 : Array (ℕ) :=
  #[48, 9, 48, 6, 47, 42, 34, 20, 46, 40, 39, 22]
private def h556L8TagAtPart4 : Array (ℕ) :=
  #[48, 15, 48, 5, 48, 12, 48, 2, 17, 33, 23, 28]
private def h556L8TagAtPart5 : Array (ℕ) :=
  #[25, 38, 31, 19]
private def h556L8TagAt (i : Fin 64) : ℕ :=
  ((if i.val < 36 then (if i.val < 12 then h556L8TagAtPart0 else (if i.val < 24 then
    h556L8TagAtPart1 else h556L8TagAtPart2)) else (if i.val < 48 then h556L8TagAtPart3 else (if
    i.val < 60 then h556L8TagAtPart4 else h556L8TagAtPart5)))).getD (i.val%12) 48

private def h556L8Tag (v : V2 8) : ℕ :=
  h556L8TagAt ⟨v.1.val*8+v.2.val, by have h := v.1.val_lt; have k := v.2.val_lt; omega⟩
private lemma h556L8O0Data : orbit (grp h556L8S0) (0, 1)=
    {v | 0≤h556L8Tag v ∧ h556L8Tag v<16} ∧ Nat.card (orbit (grp h556L8S0) (0, 1))=16 := by
  have eq := orbitCert h556L8S0 h556L8O0V h556L8O0W h556L8O0N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp h556L8S0) (0, 1)=_ at eq
  have back : ∀ i : Fin 16,h556L8Tag (h556L8O0V i)=0+i.val := by decide +kernel
  have incl : Set.range h556L8O0V ⊆ {v | 0≤h556L8Tag v ∧ h556L8Tag v<16} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ h556L8Tag _ ∧ h556L8Tag _ < _; rw [back]; omega
  have inj : Function.Injective h556L8O0V := by
    intro i j h; apply Fin.ext; have z := congrArg h556L8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range h556L8O0V = {v | 0≤h556L8Tag v ∧ h556L8Tag v<16} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma h556L8O1Data : orbit (grp h556L8S0) (1, 0)=
    {v | 16≤h556L8Tag v ∧ h556L8Tag v<32} ∧ Nat.card (orbit (grp h556L8S0) (1, 0))=16 := by
  have eq := orbitCert h556L8S0 h556L8O1V h556L8O1W h556L8O1N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp h556L8S0) (1, 0)=_ at eq
  have back : ∀ i : Fin 16,h556L8Tag (h556L8O1V i)=16+i.val := by decide +kernel
  have incl : Set.range h556L8O1V ⊆ {v | 16≤h556L8Tag v ∧ h556L8Tag v<32} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ h556L8Tag _ ∧ h556L8Tag _ < _; rw [back]; omega
  have inj : Function.Injective h556L8O1V := by
    intro i j h; apply Fin.ext; have z := congrArg h556L8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range h556L8O1V = {v | 16≤h556L8Tag v ∧ h556L8Tag v<32} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma h556L8O2Data : orbit (grp h556L8S0) (1, 3)=
    {v | 32≤h556L8Tag v ∧ h556L8Tag v<48} ∧ Nat.card (orbit (grp h556L8S0) (1, 3))=16 := by
  have eq := orbitCert h556L8S0 h556L8O2V h556L8O2W h556L8O2N (by decide +kernel)
    (by decide +kernel)
  change orbit (grp h556L8S0) (1, 3)=_ at eq
  have back : ∀ i : Fin 16,h556L8Tag (h556L8O2V i)=32+i.val := by decide +kernel
  have incl : Set.range h556L8O2V ⊆ {v | 32≤h556L8Tag v ∧ h556L8Tag v<48} := by
    rintro _ ⟨i,rfl⟩; change _ ≤ h556L8Tag _ ∧ h556L8Tag _ < _; rw [back]; omega
  have inj : Function.Injective h556L8O2V := by
    intro i j h; apply Fin.ext; have z := congrArg h556L8Tag h; rw [back,back] at z; omega
  have sz := Nat.card_range_of_injective inj
  have same : Set.range h556L8O2V = {v | 32≤h556L8Tag v ∧ h556L8Tag v<48} := by
    apply Set.eq_of_subset_of_ncard_le incl; rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
  rw [eq,same]; exact ⟨rfl,by rw [←same,sz,Nat.card_fin]⟩
private lemma h556L8Orbit : (∀ v : V2 8,primitive v ↔ v∈orbit (grp h556L8S0) (0, 1) ∨ v∈orbit
    (grp h556L8S0) (1, 0) ∨ v∈orbit (grp h556L8S0) (1, 3)) ∧ Nat.card (orbit (grp h556L8S0)
      (0, 1))=16 ∧ Nat.card (orbit (grp h556L8S0) (1, 0))=16 ∧ Nat.card (orbit (grp h556L8S0)
      (1, 3))=16 := by
  refine ⟨?_, h556L8O0Data.2, h556L8O1Data.2, h556L8O2Data.2⟩
  intro v; rw [h556L8O0Data.1, h556L8O1Data.1, h556L8O2Data.1]
  exact (by decide +kernel : ∀ x : V2 8,primitive x ↔ (0≤h556L8Tag x ∧ h556L8Tag x<16) ∨
    (16≤h556L8Tag x ∧ h556L8Tag x<32) ∨ (32≤h556L8Tag x ∧ h556L8Tag x<48)) v
private def h556L16M0 : GroupAt 16 :=
  unit (mat 16 7 0 0 3) (mat 16 7 0 0 11) (by decide +kernel)
private def h556L16M1 : GroupAt 16 :=
  unit (mat 16 3 5 14 7) (mat 16 9 5 14 13) (by decide +kernel)
private def h556L16M2 : GroupAt 16 :=
  unit (mat 16 7 7 2 1) (mat 16 9 1 14 15) (by decide +kernel)
private def h556L16S0 : Fin 3 → GroupAt 16 :=
  ![h556L16M0, h556L16M1, h556L16M2]
private def h556L16M3 : GroupAt 16 :=
  unit (mat 16 15 2 12 7) (mat 16 7 14 4 15) (by decide +kernel)
private def h556L16M4 : GroupAt 16 :=
  unit (mat 16 15 10 0 9) (mat 16 15 10 0 9) (by decide +kernel)
private def h556L16M5 : GroupAt 16 :=
  unit (mat 16 7 4 4 1) (mat 16 7 4 4 1) (by decide +kernel)
private def h556L16S1 : Fin 4 → GroupAt 16 :=
  ![h556L16M0, h556L16M3, h556L16M4, h556L16M5]
private def h556L16M6 : GroupAt 16 :=
  unit (mat 16 1 0 0 9) (mat 16 1 0 0 9) (by decide +kernel)
private def h556L16M7 : GroupAt 16 :=
  unit (mat 16 9 12 8 9) (mat 16 9 4 8 9) (by decide +kernel)
private def h556L16M8 : GroupAt 16 :=
  unit (mat 16 1 4 8 5) (mat 16 1 12 8 13) (by decide +kernel)
private def h556L16S2 : Fin 3 → GroupAt 16 :=
  ![h556L16M6, h556L16M7, h556L16M8]
private def h556L16M9 : GroupAt 16 :=
  unit (mat 16 1 8 0 1) (mat 16 1 8 0 1) (by decide +kernel)
private def h556L16S3 : Fin 2 → GroupAt 16 :=
  ![h556L16M6, h556L16M9]
private def h556L16S4 : Fin 0 → GroupAt 16 := Fin.elim0
private lemma h556L16S4Size : Nat.card (grp h556L16S4)=1 := emp _
private def h556L16M10 : GroupAt 16 :=
  unit (mat 16 1 0 0 1) (mat 16 1 0 0 1) (by decide +kernel)
private def h556L16M11 : GroupAt 16 :=
  unit (mat 16 1 8 0 9) (mat 16 1 8 0 9) (by decide +kernel)
private def h556L16S3R : Fin 4 → GroupAt 16 :=
  ![h556L16M10, h556L16M6, h556L16M9, h556L16M11]
private def h556L16S3B : Fin 0 → List (Fin 2) :=
  Fin.elim0
private def h556L16S3T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def h556L16S3N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def h556L16S3C : Fin 4 → Fin 2 → List (Fin 0) :=
  ![![[], []], ![[], []], ![[], []], ![[], []]]
private lemma h556L16S3Size : Nat.card (grp h556L16S3)=4 := by
  have h := stage h556L16S3 h556L16S4 h556L16S3R (reduce (n:=16) (d:=16) (by decide))
    h556L16S3B (by decide +kernel) h556L16S3T (by decide +kernel)
    h556L16S3N h556L16S3C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L16S4Size] at h; exact h
private def h556L16M12 : GroupAt 16 :=
  unit (mat 16 9 0 0 13) (mat 16 9 0 0 5) (by decide +kernel)
private def h556L16S2R : Fin 4 → GroupAt 16 :=
  ![h556L16M10, h556L16M7, h556L16M8, h556L16M12]
private def h556L16S2B : Fin 2 → List (Fin 3) :=
  ![[0], [1, 1]]
private def h556L16S2T : Fin 4 → List (Fin 3) :=
  ![[], [1], [2], [1, 2]]
private def h556L16S2N : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![1, 0, 3], ![2, 3, 0], ![3, 2, 1]]
private def h556L16S2C : Fin 4 → Fin 3 → List (Fin 2) :=
  ![![[0], [], []], ![[0], [1], []], ![[0], [], [0, 1]], ![[0], [1], [0, 1]]]
private lemma h556L16S2Size : Nat.card (grp h556L16S2)=16 := by
  have h := stage h556L16S2 h556L16S3 h556L16S2R (reduce (n:=16) (d:=8) (by decide))
    h556L16S2B (by decide +kernel) h556L16S2T (by decide +kernel)
    h556L16S2N h556L16S2C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L16S3Size] at h; exact h
private def h556L16M13 : GroupAt 16 :=
  unit (mat 16 9 14 4 5) (mat 16 1 10 12 5) (by decide +kernel)
private def h556L16M14 : GroupAt 16 :=
  unit (mat 16 9 6 0 11) (mat 16 9 14 0 3) (by decide +kernel)
private def h556L16M15 : GroupAt 16 :=
  unit (mat 16 1 12 12 3) (mat 16 1 12 12 11) (by decide +kernel)
private def h556L16S1R : Fin 8 → GroupAt 16 :=
  ![h556L16M10, h556L16M0, h556L16M3, h556L16M4, h556L16M5, h556L16M13, h556L16M14, h556L16M15]
private def h556L16S1B : Fin 3 → List (Fin 4) :=
  ![[0, 0], [1, 1], [0, 1, 2, 3]]
private def h556L16S1T : Fin 8 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0, 1], [0, 2], [0, 3]]
private def h556L16S1N : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 2, 3, 4], ![0, 5, 6, 7], ![5, 0, 7, 6], ![6, 7, 0, 5], ![7, 6, 5, 0], ![2, 1, 4, 3],
    ![3, 4, 1, 2], ![4, 3, 2, 1]]
private def h556L16S1C : Fin 8 → Fin 4 → List (Fin 3) :=
  ![![[], [], [], []], ![[0], [], [], []], ![[1, 1], [1], [0, 2], [1, 2, 2, 2]], ![[1, 1], [1,
    2, 2, 2], [], [1, 2, 2, 2]], ![[], [2, 2, 2], [2, 2, 2], []], ![[2, 2], [1], [2], [1, 1, 1,
    2]], ![[2, 2], [1, 1, 1, 2], [], [1, 1, 1, 2]], ![[0], [1, 1, 2], [1, 1, 2], []]]
private lemma h556L16S1Size : Nat.card (grp h556L16S1)=128 := by
  have h := stage h556L16S1 h556L16S2 h556L16S1R (reduce (n:=16) (d:=4) (by decide))
    h556L16S1B (by decide +kernel) h556L16S1T (by decide +kernel)
    h556L16S1N h556L16S1C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L16S2Size] at h; exact h
private def h556L16S0R : Fin 2 → GroupAt 16 :=
  ![h556L16M10, h556L16M1]
private def h556L16S0B : Fin 4 → List (Fin 3) :=
  ![[0], [1, 1], [1, 2], [2, 1]]
private def h556L16S0T : Fin 2 → List (Fin 3) :=
  ![[], [1]]
private def h556L16S0N : Fin 2 → Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![1, 0, 0]]
private def h556L16S0C : Fin 2 → Fin 3 → List (Fin 4) :=
  ![![[0], [], [1, 3]], ![[1, 0, 1], [1], [2]]]
private lemma h556L16S0Size : Nat.card (grp h556L16S0)=256 := by
  have h := stage h556L16S0 h556L16S1 h556L16S0R (reduce (n:=16) (d:=2) (by decide))
    h556L16S0B (by decide +kernel) h556L16S0T (by decide +kernel)
    h556L16S0N h556L16S0C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [h556L16S1Size] at h; exact h
private lemma h556L16Bridge : grp h556L16S0=generated 16 h556 := bridge h556 h556L16S0
    (by decide +kernel)
private lemma h556L16Size : Nat.card (generated 16 h556)=256 := h556L16Bridge ▸ h556L16S0Size
private lemma h556L16Index : (generated 16 h556).index=96 := by
  have h := (generated 16 h556).index_mul_card; rw [h556L16Size] at h
  have a : Nat.card (GroupAt 16)=24576 := ambient2 3
  rw [a] at h; exact Nat.eq_of_mul_eq_mul_right (by decide) h
/-- Exact finite orders, indices and primitive-point orbits for these generators. -/
public def ImageData : Prop :=
    Nat.card (generated 2 h556)=2 ∧ (generated 2 h556).index=3 ∧
    Nat.card (generated 4 h556)=16 ∧ (generated 4 h556).index=6 ∧
    Nat.card (generated 8 h556)=64 ∧ (generated 8 h556).index=24 ∧
    ((∀ v : V2 8,primitive v ↔ v∈orbit (generated 8 h556) (0, 1) ∨ v∈orbit (generated 8 h556)
      (1, 0) ∨ v∈orbit (generated 8 h556) (1, 3)) ∧ Nat.card (orbit (generated 8 h556) (0,
        1))=16 ∧ Nat.card (orbit (generated 8 h556) (1, 0))=16 ∧ Nat.card (orbit
          (generated 8 h556) (1, 3))=16) ∧
    Nat.card (generated 16 h556)=256 ∧ (generated 16 h556).index=96
private lemma ImageDataProof : ImageData := by
  exact ⟨h556L2Size,
    h556L2Index,
    h556L4Size,
    h556L4Index,
    h556L8Size,
    h556L8Index,
    (by rw [←h556L8Bridge]; exact h556L8Orbit),
    h556L16Size,
    h556L16Index⟩

open WeierstrassCurve WeierstrassCurve.Affine
/-- The integral model x³+x²−28x+48, at a finite modulus. -/
@[expose] public def E (n : ℕ) : Affine (ZMod n) := ⟨0,1,0,-28,48⟩
/-- The rational model y²=x³+x²−28x+48. -/
@[expose] public def Qcurve : WeierstrassCurve ℚ := ⟨0,1,0,-28,48⟩
/-- Full rational sixteen-torsion in a good reduction. -/
public def Full (p : ℕ) [Fact p.Prime] := ∃ h : (ZMod 16 × ZMod 16) →+ (E p).Point,
    Function.Injective h
private def onPoint (p : ℕ) [Fact p.Prime] (x y : ℕ) (h : (E p).Nonsingular x y) := Point.some _ _ h
private lemma obstruction (p : ℕ) [hp : Fact p.Prime] (full : Full p) : ∃ m : ℕ,
    Nat.card (E p).Point=256*m ∧ ∀ Q : (E p).Point,(16*m) • Q=0 := by
  obtain ⟨h,inj⟩ := full; let H := h.range; have c : Nat.card H=256 := by
    change Nat.card (Set.range h)=256
    rw [Nat.card_congr (Equiv.ofInjective h inj).symm,Nat.card_prod,Nat.card_zmod]
  refine ⟨H.index,by rw [←H.index_mul_card,c,Nat.mul_comm],?_⟩
  intro q; obtain ⟨z,eq⟩ := H.nsmul_index_mem q
  rw [Nat.mul_comm,mul_nsmul,←eq,←map_nsmul]
  have z0 := (by decide +kernel : ∀ a : ZMod 16 × ZMod 16,(16:ℕ) • a=0) z
  rw [z0,map_zero]
private def bad (p m : ℕ) [Fact p.Prime] := ∃ Q : (E p).Point,(16*m) • Q≠0
@[expose] public local instance prime241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
@[expose] public local instance prime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩
@[expose] public local instance prime769 : Fact (Nat.Prime 769) := ⟨by norm_num⟩
@[expose] public local instance prime977 : Fact (Nat.Prime 977) := ⟨by norm_num⟩
@[expose] public local instance prime1009 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
@[expose] public local instance prime1217 : Fact (Nat.Prime 1217) := ⟨by norm_num⟩
@[expose] public local instance prime1249 : Fact (Nat.Prime 1249) := ⟨by norm_num⟩
@[expose] public local instance prime1297 : Fact (Nat.Prime 1297) := ⟨by norm_num⟩
@[expose] public local instance prime1489 : Fact (Nat.Prime 1489) := ⟨by norm_num⟩
@[expose] public local instance prime1553 : Fact (Nat.Prime 1553) := ⟨by norm_num⟩
@[expose] public local instance prime1601 : Fact (Nat.Prime 1601) := ⟨by norm_num⟩
@[expose] public local instance prime1777 : Fact (Nat.Prime 1777) := ⟨by norm_num⟩
@[expose] public local instance prime1873 : Fact (Nat.Prime 1873) := ⟨by norm_num⟩
@[expose] public local instance prime2017 : Fact (Nat.Prime 2017) := ⟨by norm_num⟩
@[expose] public local instance prime2081 : Fact (Nat.Prime 2081) := ⟨by norm_num⟩
@[expose] public local instance prime2113 : Fact (Nat.Prime 2113) := ⟨by norm_num⟩
@[expose] public local instance prime2129 : Fact (Nat.Prime 2129) := ⟨by norm_num⟩
@[expose] public local instance prime2273 : Fact (Nat.Prime 2273) := ⟨by norm_num⟩
@[expose] public local instance prime2593 : Fact (Nat.Prime 2593) := ⟨by norm_num⟩
@[expose] public local instance prime2609 : Fact (Nat.Prime 2609) := ⟨by norm_num⟩
@[expose] public local instance prime2657 : Fact (Nat.Prime 2657) := ⟨by norm_num⟩
@[expose] public local instance prime2753 : Fact (Nat.Prime 2753) := ⟨by norm_num⟩
@[expose] public local instance prime2801 : Fact (Nat.Prime 2801) := ⟨by norm_num⟩
@[expose] public local instance prime2833 : Fact (Nat.Prime 2833) := ⟨by norm_num⟩
@[expose] public local instance prime2897 : Fact (Nat.Prime 2897) := ⟨by norm_num⟩
@[expose] public local instance prime3041 : Fact (Nat.Prime 3041) := ⟨by norm_num⟩
@[expose] public local instance prime3089 : Fact (Nat.Prime 3089) := ⟨by norm_num⟩
@[expose] public local instance prime3121 : Fact (Nat.Prime 3121) := ⟨by norm_num⟩
@[expose] public local instance prime3137 : Fact (Nat.Prime 3137) := ⟨by norm_num⟩
@[expose] public local instance prime3169 : Fact (Nat.Prime 3169) := ⟨by norm_num⟩
@[expose] public local instance prime3217 : Fact (Nat.Prime 3217) := ⟨by norm_num⟩
@[expose] public local instance prime3313 : Fact (Nat.Prime 3313) := ⟨by norm_num⟩
@[expose] public local instance prime3329 : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
@[expose] public local instance prime3361 : Fact (Nat.Prime 3361) := ⟨by norm_num⟩
@[expose] public local instance prime3617 : Fact (Nat.Prime 3617) := ⟨by norm_num⟩
@[expose] public local instance prime3697 : Fact (Nat.Prime 3697) := ⟨by norm_num⟩
@[expose] public local instance prime3761 : Fact (Nat.Prime 3761) := ⟨by norm_num⟩
@[expose] public local instance prime3793 : Fact (Nat.Prime 3793) := ⟨by norm_num⟩
@[expose] public local instance prime3889 : Fact (Nat.Prime 3889) := ⟨by norm_num⟩
@[expose] public local instance prime4001 : Fact (Nat.Prime 4001) := ⟨by norm_num⟩
@[expose] public local instance prime4049 : Fact (Nat.Prime 4049) := ⟨by norm_num⟩
@[expose] public local instance prime4129 : Fact (Nat.Prime 4129) := ⟨by norm_num⟩
@[expose] public local instance prime4177 : Fact (Nat.Prime 4177) := ⟨by norm_num⟩
@[expose] public local instance prime4241 : Fact (Nat.Prime 4241) := ⟨by norm_num⟩
@[expose] public local instance prime4273 : Fact (Nat.Prime 4273) := ⟨by norm_num⟩
@[expose] public local instance prime4289 : Fact (Nat.Prime 4289) := ⟨by norm_num⟩
@[expose] public local instance prime4337 : Fact (Nat.Prime 4337) := ⟨by norm_num⟩
@[expose] public local instance prime4481 : Fact (Nat.Prime 4481) := ⟨by norm_num⟩
@[expose] public local instance prime4513 : Fact (Nat.Prime 4513) := ⟨by norm_num⟩
@[expose] public local instance prime4561 : Fact (Nat.Prime 4561) := ⟨by norm_num⟩
@[expose] public local instance prime4657 : Fact (Nat.Prime 4657) := ⟨by norm_num⟩
@[expose] public local instance prime4673 : Fact (Nat.Prime 4673) := ⟨by norm_num⟩
@[expose] public local instance prime4721 : Fact (Nat.Prime 4721) := ⟨by norm_num⟩
@[expose] public local instance prime4801 : Fact (Nat.Prime 4801) := ⟨by norm_num⟩
@[expose] public local instance prime4817 : Fact (Nat.Prime 4817) := ⟨by norm_num⟩
@[expose] public local instance prime4993 : Fact (Nat.Prime 4993) := ⟨by norm_num⟩
@[expose] public local instance prime5009 : Fact (Nat.Prime 5009) := ⟨by norm_num⟩
@[expose] public local instance prime5153 : Fact (Nat.Prime 5153) := ⟨by norm_num⟩
@[expose] public local instance prime5233 : Fact (Nat.Prime 5233) := ⟨by norm_num⟩
@[expose] public local instance prime5281 : Fact (Nat.Prime 5281) := ⟨by norm_num⟩
@[expose] public local instance prime5297 : Fact (Nat.Prime 5297) := ⟨by norm_num⟩
@[expose] public local instance prime5393 : Fact (Nat.Prime 5393) := ⟨by norm_num⟩
@[expose] public local instance prime5441 : Fact (Nat.Prime 5441) := ⟨by norm_num⟩
private lemma exclude0 : bad 241 1 := by
  use onPoint 241 0 17 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude1 : bad 257 1 := by
  use onPoint 257 1 104 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude2 : bad 769 3 := by
  use onPoint 769 0 369 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude3 : bad 977 4 := by
  use onPoint 977 1 379 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude4 : bad 1009 4 := by
  use onPoint 1009 0 413 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude5 : bad 1217 5 := by
  use onPoint 1217 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude6 : bad 1249 5 := by
  use onPoint 1249 0 430 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude7 : bad 1297 5 := by
  use onPoint 1297 0 207 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude8 : bad 1489 6 := by
  use onPoint 1489 0 724 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude9 : bad 1553 6 := by
  use onPoint 1553 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude10 : bad 1601 6 := by
  use onPoint 1601 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude11 : bad 1777 7 := by
  use onPoint 1777 0 608 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude12 : bad 1873 7 := by
  use onPoint 1873 0 812 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude13 : bad 2017 8 := by
  use onPoint 2017 0 985 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude14 : bad 2081 8 := by
  use onPoint 2081 6 894 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude15 : bad 2113 8 := by
  use onPoint 2113 0 184 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude16 : bad 2129 8 := by
  use onPoint 2129 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude17 : bad 2273 9 := by
  use onPoint 2273 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude18 : bad 2593 10 := by
  use onPoint 2593 0 846 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude19 : bad 2609 10 := by
  use onPoint 2609 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude20 : bad 2657 10 := by
  use onPoint 2657 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude21 : bad 2753 11 := by
  use onPoint 2753 1 91 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude22 : bad 2801 11 := by
  use onPoint 2801 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude23 : bad 2833 11 := by
  use onPoint 2833 0 1389 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude24 : bad 2897 11 := by
  use onPoint 2897 1 710 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude25 : bad 3041 12 := by
  use onPoint 3041 1 420 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude26 : bad 3089 12 := by
  use onPoint 3089 1 1461 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude27 : bad 3121 12 := by
  use onPoint 3121 0 321 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude28 : bad 3137 12 := by
  use onPoint 3137 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude29 : bad 3169 12 := by
  use onPoint 3169 0 406 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude30 : bad 3217 13 := by
  use onPoint 3217 0 886 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude31 : bad 3313 13 := by
  use onPoint 3313 0 564 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude32 : bad 3329 13 := by
  use onPoint 3329 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude33 : bad 3361 13 := by
  use onPoint 3361 0 232 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude34 : bad 3617 14 := by
  use onPoint 3617 1 920 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude35 : bad 3697 14 := by
  use onPoint 3697 0 1549 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude36 : bad 3761 15 := by
  use onPoint 3761 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude37 : bad 3793 15 := by
  use onPoint 3793 0 1286 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude38 : bad 3889 15 := by
  use onPoint 3889 0 1678 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude39 : bad 4001 16 := by
  use onPoint 4001 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude40 : bad 4049 16 := by
  use onPoint 4049 1 562 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude41 : bad 4129 16 := by
  use onPoint 4129 0 1637 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude42 : bad 4177 16 := by
  use onPoint 4177 0 65 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude43 : bad 4241 17 := by
  use onPoint 4241 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude44 : bad 4273 17 := by
  use onPoint 4273 0 1086 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude45 : bad 4289 17 := by
  use onPoint 4289 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude46 : bad 4337 17 := by
  use onPoint 4337 1 936 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude47 : bad 4481 17 := by
  use onPoint 4481 1 1024 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude48 : bad 4481 18 := by
  use onPoint 4481 1 1024 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude49 : bad 4513 18 := by
  use onPoint 4513 0 739 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude50 : bad 4561 18 := by
  use onPoint 4561 0 1122 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude51 : bad 4657 18 := by
  use onPoint 4657 0 1066 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude52 : bad 4673 18 := by
  use onPoint 4673 1 2302 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude53 : bad 4721 18 := by
  use onPoint 4721 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude54 : bad 4801 19 := by
  use onPoint 4801 0 1300 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude55 : bad 4817 19 := by
  use onPoint 4817 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude56 : bad 4993 19 := by
  use onPoint 4993 0 71 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude57 : bad 4993 20 := by
  use onPoint 4993 0 71 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude58 : bad 5009 20 := by
  use onPoint 5009 1 1354 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude59 : bad 5153 20 := by
  use onPoint 5153 1 634 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude60 : bad 5233 20 := by
  use onPoint 5233 0 1130 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude61 : bad 5233 21 := by
  use onPoint 5233 0 1130 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude62 : bad 5281 21 := by
  use onPoint 5281 0 73 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude63 : bad 5297 21 := by
  use onPoint 5297 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private lemma exclude64 : bad 5393 21 := by
  use onPoint 5393 1 2366 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
  decide +kernel
private def batch0 : List (ℕ × ℕ) := [(241, 1), (257, 1), (769, 3), (977, 4), (1009, 4),
    (1217, 5), (1249, 5), (1297, 5)]
private lemma badBatch0 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch0) : bad p m := by
  simp only [batch0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude0
  · exact exclude1
  · exact exclude2
  · exact exclude3
  · exact exclude4
  · exact exclude5
  · exact exclude6
  · exact exclude7
private def batch1 : List (ℕ × ℕ) := [(1489, 6), (1553, 6), (1601, 6), (1777, 7), (1873, 7),
    (2017, 8), (2081, 8), (2113, 8)]
private lemma badBatch1 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch1) : bad p m := by
  simp only [batch1,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude8
  · exact exclude9
  · exact exclude10
  · exact exclude11
  · exact exclude12
  · exact exclude13
  · exact exclude14
  · exact exclude15
private def batch2 : List (ℕ × ℕ) := [(2129, 8), (2273, 9), (2593, 10), (2609, 10), (2657,
    10), (2753, 11), (2801, 11), (2833, 11)]
private lemma badBatch2 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch2) : bad p m := by
  simp only [batch2,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude16
  · exact exclude17
  · exact exclude18
  · exact exclude19
  · exact exclude20
  · exact exclude21
  · exact exclude22
  · exact exclude23
private def batch3 : List (ℕ × ℕ) := [(2897, 11), (3041, 12), (3089, 12), (3121, 12), (3137,
    12), (3169, 12), (3217, 13), (3313, 13)]
private lemma badBatch3 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch3) : bad p m := by
  simp only [batch3,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude24
  · exact exclude25
  · exact exclude26
  · exact exclude27
  · exact exclude28
  · exact exclude29
  · exact exclude30
  · exact exclude31
private def batch4 : List (ℕ × ℕ) := [(3329, 13), (3361, 13), (3617, 14), (3697, 14), (3761,
    15), (3793, 15), (3889, 15), (4001, 16)]
private lemma badBatch4 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch4) : bad p m := by
  simp only [batch4,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude32
  · exact exclude33
  · exact exclude34
  · exact exclude35
  · exact exclude36
  · exact exclude37
  · exact exclude38
  · exact exclude39
private def batch5 : List (ℕ × ℕ) := [(4049, 16), (4129, 16), (4177, 16), (4241, 17), (4273,
    17), (4289, 17), (4337, 17), (4481, 17)]
private lemma badBatch5 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch5) : bad p m := by
  simp only [batch5,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude40
  · exact exclude41
  · exact exclude42
  · exact exclude43
  · exact exclude44
  · exact exclude45
  · exact exclude46
  · exact exclude47
private def batch6 : List (ℕ × ℕ) := [(4481, 18), (4513, 18), (4561, 18), (4657, 18), (4673,
    18), (4721, 18), (4801, 19), (4817, 19)]
private lemma badBatch6 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch6) : bad p m := by
  simp only [batch6,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude48
  · exact exclude49
  · exact exclude50
  · exact exclude51
  · exact exclude52
  · exact exclude53
  · exact exclude54
  · exact exclude55
private def batch7 : List (ℕ × ℕ) := [(4993, 19), (4993, 20), (5009, 20), (5153, 20), (5233,
    20), (5233, 21), (5281, 21), (5297, 21)]
private lemma badBatch7 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch7) : bad p m := by
  simp only [batch7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude56
  · exact exclude57
  · exact exclude58
  · exact exclude59
  · exact exclude60
  · exact exclude61
  · exact exclude62
  · exact exclude63
private def batch8 : List (ℕ × ℕ) := [(5393, 21)]
private lemma badBatch8 (p m : ℕ) [Fact p.Prime] (mem : (p, m) ∈ batch8) : bad p m := by
  simp only [batch8,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem; exact exclude64
private def batches : List (List (ℕ × ℕ)) := [batch0, batch1, batch2, batch3, batch4, batch5,
    batch6, batch7, batch8]
private lemma exhaustive {p m : ℕ} [hp : Fact p.Prime] (p1 : p % 16 = 1) (small : p < 5441)
    (hasse : ((p : ℤ) + 1 - 256 * m) ^ 2 ≤ 4 * p) : bad p m := by
  have bound : m<23 := by
    by_contra! h; have z : ((p:ℤ)+1-256*m)≤ -447 := by omega
    nlinarith [sq_nonneg ((p:ℤ)+1-256*m+447)]
  let j : Fin 341 := ⟨p/16,by omega⟩; let k : Fin 23 := ⟨m,bound⟩
  have eq : 16*j.val+1=p := by dsimp [j]; omega
  have check := (by decide +kernel : ∀ (i : Fin 341) (n : Fin 23),let q := 16*i.val+1
    1<q → q.minFac=q → q<5441 → ((q:ℤ)+1-256*n.val)^2≤4*q → batches.flatten.contains (q,
      n.val)=true) j k
  dsimp only at check; rw [eq] at check
  obtain ⟨batch,mem,hit⟩ := List.mem_flatten.mp (List.contains_iff_mem.mp
    (check hp.out.one_lt hp.out.minFac_eq small hasse))
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact badBatch0 p m hit
  · exact badBatch1 p m hit
  · exact badBatch2 p m hit
  · exact badBatch3 p m hit
  · exact badBatch4 p m hit
  · exact badBatch5 p m hit
  · exact badBatch6 p m hit
  · exact badBatch7 p m hit
  · exact badBatch8 p m hit

private lemma on2081x3 : (E 2081).Nonsingular (3:ℕ) (0:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on2081x6 : (E 2081).Nonsingular (6:ℕ) (894:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on5441x103 : (E 5441).Nonsingular (103:ℕ) (378:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on5441x132 : (E 5441).Nonsingular (132:ℕ) (1049:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on5441x163 : (E 5441).Nonsingular (163:ℕ) (0:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on5441x3 : (E 5441).Nonsingular (3:ℕ) (0:ℕ) := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private def P : (E 5441).Point := onPoint 5441 103 378 on5441x103
private def Q : (E 5441).Point := onPoint 5441 132 1049 on5441x132
private lemma precise : 8 • P=onPoint 5441 163 0 on5441x163 ∧
    8 • Q=onPoint 5441 3 0 on5441x3 ∧
    16 • P=0 ∧ 16 • Q=0 := by decide +kernel
private def multiples {G : Type*} [AddCommGroup G] (u : G) (kill : 16 • u = 0) : ZMod 16→+G where
  toFun x := x.val • u
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add,←add_nsmul]; let a := x.val+y.val
    have eq := congrArg (fun n : ℕ => n • u) (Nat.mod_add_div a 16)
    have k0 : (16*(a/16)) • u=0 := by
      rw [mul_nsmul,kill,nsmul_zero]
    rw [add_nsmul,k0,add_zero] at eq; exact eq
private lemma full : Full 5441 := by
  let h := (multiples P precise.2.2.1).coprod (multiples Q precise.2.2.2)
  refine ⟨h,?_⟩; intro a b eq; have z : h (a-b)=0 := by rw [map_sub,eq,sub_self]
  have cert : ∀ i j : ZMod 16,i.val • P+j.val • Q=0 → i=0 ∧ j=0 := by decide +kernel
  have e := cert (a-b).1 (a-b).2 z
  exact sub_eq_zero.mp (Prod.ext e.1 e.2)
/-- The standard Hasse bound on good prime fields. -/
public def Hasse := ∀ (p : ℕ) [Fact p.Prime],p≠2 → p≠5 →
  ((p:ℤ)+1-Nat.card (E p).Point)^2≤4*p
private lemma count (hasse : Hasse) : Nat.card (E 5441).Point=5376 := by
  obtain ⟨m,h,_⟩ := obstruction _ full; have bound := @hasse 5441 prime5441 (by decide) (by decide)
  rw [h] at bound; push_cast at bound
  have low : (21:ℤ)≤m := by by_contra! z; nlinarith [sq_nonneg (5442-256*(m:ℤ)-322)]
  have high : (m:ℤ)≤21 := by by_contra! z; nlinarith [sq_nonneg (5442-256*(m:ℤ)+190)]
  omega
private lemma earlier (hasse : Hasse) (p : ℕ) [Fact p.Prime] (good : p ≠ 2 ∧ p ≠ 5)
    (r : p % 16 = 1) (small : p < 5441) : ¬Full p := by
  intro h; obtain ⟨m,eq,k⟩ := obstruction p h; have H := hasse p good.1 good.2
  rw [eq] at H; push_cast at H; obtain ⟨Q,nz⟩ := exhaustive r small H; exact nz (k Q)
private def point2081 : (E 2081).Point := onPoint 2081 6 894 on2081x6
private lemma at2081 (hasse : Hasse) : Nat.card (E 2081).Point=2048 ∧
    128 • point2081=onPoint 2081 3 0 on2081x3 := by
  have order : addOrderOf point2081=256 := by
    have z : (256:ℕ) • point2081=0 := by decide +kernel
    have h : (128:ℕ) • point2081≠0 := by decide +kernel
    have d := addOrderOf_dvd_of_nsmul_eq_zero z
    have l := Nat.le_of_dvd (by decide : 0<256) d
    have n : ¬addOrderOf point2081∣128 := fun dv => h (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)
    have test : ∀ i : Fin 257,i.val∣256 → ¬i.val∣128 → i.val=256 := by decide +kernel
    exact test ⟨_,Nat.lt_succ_of_le l⟩ d n
  have d := addOrderOf_dvd_natCard point2081; rw [order] at d; obtain ⟨m,h⟩ := d
  have z := @hasse 2081 prime2081 (by decide) (by decide); rw [h] at z; push_cast at z
  have low : (8:ℤ)≤m := by by_contra! k; nlinarith [sq_nonneg (2082-256*(m:ℤ)-290)]
  have high : (m:ℤ)≤8 := by by_contra! k; nlinarith [sq_nonneg (2082-256*(m:ℤ)+222)]
  exact ⟨by omega,by decide +kernel⟩
/-- Explicit witnesses for the two good reductions at 2081 and 5441. -/
public def Witnesses : Prop := 8 • P=onPoint 5441 163 0 on5441x163 ∧
  8 • Q=onPoint 5441 3 0 on5441x3 ∧
  16 • P=0 ∧ 16 • Q=0 ∧ 128 • point2081=onPoint 2081 3 0 on2081x3
private lemma certPoints (hasse : Hasse) : Witnesses :=
  ⟨precise.1,precise.2.1,precise.2.2.1,precise.2.2.2,(at2081 hasse).2⟩
end FirstSplit
open FirstSplit
attribute [local instance] FirstSplit.prime5441 FirstSplit.prime2081

/-- **The first completely split prime of the sixteen-division field at j equal to 78608.**
For E: y²=x³+x²−28x+48=(x−3)(x²+4x−16) we have c₄=1360, Δ=32000 and j=78608.
The classified mod-16 image H556 is generated by
$\begin{pmatrix}7&0\\0&3\end{pmatrix}$, $\begin{pmatrix}3&5\\14&7\end{pmatrix}$ and
$\begin{pmatrix}7&7\\2&1\end{pmatrix}$. Its images at 2,4,8,16 have respective orders
2,16,64,256 and indices 3,6,24,96. Its three orbits of primitive mod-8 vectors have
16 elements each. In particular the sixteen-division field has degree 256.

The least good prime at which the full sixteen-torsion is rational is 5441. There
(103,378) and (132,1049) generate a copy of (ℤ/16)²; their octuples are (163,0) and
(3,0), and the group order is 5376. For an earlier split prime, the Weil determinant
forces p≡1 mod 16. Hasse forces the group order to be 256m with (p+1−256m)²≤4p. Full
sixteen-torsion would then force [16m] to kill every point. A point with nonzero
[16m] multiple excludes each of the 65 possible pairs with p<5441. At 2081 the group
has 2048 points but [128](6,894)=(3,0). Group order divisibility alone does not suffice.
Only the Hasse bound, Weil determinant and usual good-reduction splitting criterion
are inputs for the least-prime assertion; the classification is used for H556 only.

Source: J. Rouse and D. Zureick-Brown, *Elliptic curves over Q and 2-adic images of Galois*,
[Figure 1, p. 3](https://arxiv.org/pdf/1402.5997#page=3) and
[Example A.3, p. 32](https://arxiv.org/pdf/1402.5997#page=32), identifies the group and
reports the least split prime. The finite exclusion and orbit counts are proved here. -/
public theorem the_first_completely_split_prime_of_the_sixteen_division_field_at_j_78608
    {G : Type*} [Group G] (r : G →* GroupAt 16) (image : r.range = generated 16 h556)
    (frob : ℕ → G) (comparison : ∀
      (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → (r (frob p) = 1 ↔ Full p))
    (hasse : Hasse) (weil : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → Full p → p % 16 = 1) :
    Nat.card r.range=256 ∧ r (frob 5441)=1 ∧
    (∀ (p : ℕ) [Fact p.Prime],p≠2 → p≠5 → r (frob p)=1 → 5441≤p) ∧
    Witnesses ∧ ImageData ∧ Full 5441 ∧ Nat.card (E 5441).Point=5376 ∧
    (∀ (p : ℕ) [Fact p.Prime],p≠2 → p≠5 → Full p → 5441≤p) ∧
    Nat.card (E 2081).Point=2048 ∧ Qcurve.c₄=1360 ∧ Qcurve.Δ=32000 ∧
      Qcurve.c₄^3/Qcurve.Δ=78608 := by
  have least (p : ℕ) [Fact p.Prime] (n2 : p≠2) (n5 : p≠5) (h : Full p) : 5441≤p := by
    by_contra! small; exact earlier hasse p ⟨n2,n5⟩ (weil p n2 n5 h) small h
  exact ⟨image ▸ h556L16Size,(comparison _ (by decide) (by decide)).mpr full,
    fun p _ n2 n5 v => least p n2 n5 ((comparison p n2 n5).mp v),
    certPoints hasse,ImageDataProof,full,
    count hasse,least,(at2081 hasse).1,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
