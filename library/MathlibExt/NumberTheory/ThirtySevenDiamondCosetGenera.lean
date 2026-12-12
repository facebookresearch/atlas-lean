/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.GammaH
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace MetaMathlibExt
namespace DiamondThirtySeven

private abbrev F := ZMod 37
local instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Indices in the projective diamond group for the six covers, in increasing subgroup order. -/
@[expose] public def sheets : Fin 6 → ℕ := ![18,9,6,3,2,1]

/-- Scalar subgroup in the units, including both signs. -/
public def scalars (k : Fin 6) : Subgroup (ZMod 37)ˣ where
  carrier := {u | u^(36/sheets k)=1}
  one_mem' := one_pow _
  mul_mem' := fun {x y} hx hy => by change (x*y)^_=1; rw [mul_pow,hx,hy,one_mul]
  inv_mem' := fun {x} hx => by change x⁻¹^_=1; rw [inv_pow,hx,inv_one]

/-- The actual right cosets of the congruence subgroup with prescribed diagonal scalars. -/
public abbrev Cosets (k : Fin 6) := Quotient (QuotientGroup.rightRel (GammaH 37 (scalars k)))

/-- A projective direction and an exponent of the remaining scalar. -/
public abbrev Flags (k : Fin 6) := Fin 38 × Fin (sheets k)

private def lg : Fin 37 → ℕ :=
  ![0,0,1,26,2,23,27,32,3,16,24,30,28,11,33,13,4,7,17,35,25,22,31,15,
  29,10,12,6,34,21,14,9,5,20,8,19,18]
private lemma pos (k : Fin 6) : 0<sheets k := by revert k; decide
private def key (k : Fin 6) (c d : F) : Flags k :=
  (if c=0 then 37 else ⟨(d/c).val,by have := ZMod.val_lt (d/c); omega⟩,
   ⟨lg (if c=0 then d else c)%(sheets k),Nat.mod_lt _ (pos k)⟩)
private def reprRow (k : Fin 6) (v : Flags k) : F × F :=
  let r : F := 2^v.2.val
  if v.1=37 then (0,r) else (r,r*v.1.val)
private lemma roundTrip : ∀ k (v : Flags k), key k (reprRow k v).1 (reprRow k v).2=v := by
  decide +kernel
private lemma repr_ne : ∀ k (v : Flags k), reprRow k v≠0 := by decide +kernel

private lemma normalize_spec (k : Fin 6) (c d : F) (hn : (c, d) ≠ 0) :
    ∃ u : F, u^(36/sheets k)=1 ∧
      (c,d)=(u*(reprRow k (key k c d)).1,u*(reprRow k (key k c d)).2) := by
  let u := (if c=0 then d else c)/2^(lg (if c=0 then d else c)%sheets k)
  refine ⟨u,?_⟩
  exact (by decide +kernel : ∀ (j : Fin 6) (x y : F), (x,y)≠0 →
    let t := (if x=0 then y else x)/2^(lg (if x=0 then y else x)%sheets j)
    t^(36/sheets j)=1 ∧ (x,y)=(t*(reprRow j (key j x y)).1,t*(reprRow j (key j x y)).2)) k c d hn

private lemma key_scale (k : Fin 6) (c d u : F) (hu : u ^ (36 / sheets k) = 1) :
    key k (u*c) (u*d)=key k c d := by
  have nn : ∀ j, 36/sheets j≠0 := by decide
  have un : u≠0 := by rintro rfl; simp [zero_pow (nn k)] at hu
  have tab : ∀ (j : Fin 6) (u w : F),
      u^(36/sheets j)=1 → w≠0 → lg (u*w)%sheets j=lg w%sheets j := by decide +kernel
  by_cases hc : c=0
  · subst c; by_cases h : d=0 <;> simp [key,h,tab,hu]
  · have hd : u*d/(u*c)=d/c := by field_simp
    simp [key,hc,un,hd,tab,hu]

private def idx (k : Fin 6) (g : SL(2, ℤ)) := key k (g 1 0) (g 1 1)
private lemma nonzero (g : SL(2, ℤ)) : (((g 1 0:F),(g 1 1:F)) : F × F) ≠ 0 := by
  have h := congrArg (fun n : ℤ => (n:F)) g.det_coe
  rw [det_fin_two] at h; push_cast at h
  intro eq; obtain ⟨a,b⟩ := Prod.ext_iff.mp eq
  change (g 1 0:F)=0 at a; change (g 1 1:F)=0 at b
  simp [a,b] at h

private lemma membership {k : Fin 6} (g : SL(2, ℤ)) : g ∈ GammaH 37 (scalars k) ↔
    (g 1 0:F)=0 ∧ (g 1 1:F)^(36/sheets k)=1 := by
  rw [mem_GammaH_iff]; constructor
  · rintro ⟨h,hu⟩; refine ⟨Gamma0_mem.mp h,?_⟩
    exact congrArg Units.val hu
  · rintro ⟨h,hu⟩; refine ⟨Gamma0_mem.mpr h, Units.ext ?_⟩; exact hu

private lemma rel (k : Fin 6) (A B : SL(2, ℤ)) :
    B * A⁻¹ ∈ GammaH 37 (scalars k) ↔ idx k A = idx k B := by
  let a : F := A 0 0; let b : F := A 0 1; let c : F := A 1 0; let d : F := A 1 1
  let C : F := B 1 0; let D : F := B 1 1
  have detA : a*d-b*c=1 := by
    have h := A.det_coe; rw [det_fin_two] at h
    have H := congrArg (fun n : ℤ => (n:F)) h
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one,a,b,c,d] using H
  have eqs : ((B*A⁻¹) 1 0:F)=C*d-D*c ∧ ((B*A⁻¹) 1 1:F)=D*a-C*b := by
    simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,
      Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two,a,b,c,d,C,D]; constructor <;> ring
  rw [membership,eqs.1,eqs.2]; change _ ↔ key k c d=key k C D
  constructor
  · rintro ⟨h,hU⟩
    have e : (D*a-C*b)*c=C := by linear_combination C*detA-a*h
    have e' : (D*a-C*b)*d=D := by linear_combination D*detA-b*h
    exact (e ▸ e' ▸ key_scale k c d _ hU).symm
  · intro h
    obtain ⟨u,hu,h1⟩ := normalize_spec k c d (nonzero A)
    obtain ⟨v,hv,h2⟩ := normalize_spec k C D (nonzero B)
    rw [←h] at h2
    have nn : ∀ j, 36/sheets j≠0 := by decide
    have un : u≠0 := by rintro rfl; simp [zero_pow (nn k)] at hu
    let q := v/u
    have e1 : C=q*c := by
      have := congrArg Prod.fst h1; have := congrArg Prod.fst h2
      dsimp at *; field_simp [q]; grind
    have e2 : D=q*d := by
      have := congrArg Prod.snd h1; have := congrArg Prod.snd h2
      dsimp at *; field_simp [q]; grind
    rw [e1,e2,show q*c*d-q*d*c=0 by ring,show q*d*a-q*c*b=q by linear_combination q*detA]
    simp [q,div_pow,hu,hv]

private lemma liftRow (c d : F) (h : (c, d) ≠ 0) :
    ∃ g : SL(2, ℤ), (g 1 0 : F) = c ∧ (g 1 1 : F) = d := by
  let a := if c=0 then 37 else c.val
  have choice : ∀ c d : F, (c,d)≠0 → ∃ j : Fin 12,
      Nat.Coprime (if c=0 then 37 else c.val) (d.val + 37*j.val) := by decide +kernel
  obtain ⟨j,hj⟩ := choice c d h
  let b := d.val+37*j.val
  have bez := Nat.gcd_eq_gcd_ab a b
  change a.Coprime b at hj; rw [hj.gcd_eq_one] at bez
  let M : SL(2,ℤ) := ⟨!![a.gcdB b,-(a.gcdA b);(a:ℤ),(b:ℤ)],by
    rw [Matrix.det_fin_two_of]; linear_combination -bez⟩
  refine ⟨M,?_,?_⟩
  · change (((a:ℕ):ℤ):F)=c; by_cases h : c=0 <;> simp [a,h,show (37:F)=0 from rfl]
  · change (((b:ℕ):ℤ):F)=d; simp [b,show (37:F)=0 from rfl]

private noncomputable def cosetEquiv (k : Fin 6) : Cosets k ≃ Flags k :=
  Equiv.ofBijective (Quotient.lift (idx k) (fun g g' h =>
    (rel k g g').mp (QuotientGroup.rightRel_apply.mp h)))
    ⟨fun q q' => Quotient.inductionOn₂ q q' (fun g g' h => Quotient.sound
      (QuotientGroup.rightRel_apply.mpr ((rel k g g').mpr h))),fun v => by
      obtain ⟨g,h1,h2⟩ := liftRow _ _ (repr_ne k v)
      refine ⟨Quotient.mk _ g,?_⟩; change key k _ _=v
      rw [h1,h2]; exact roundTrip k v⟩

private def raw (j : Fin 3) (w : F × F) : F × F :=
  ![(w.2,-w.1),(w.2,w.2-w.1),(w.1,w.2+w.1)] j

/-- The actions of the elliptic generators and the cusp translation on directions with a scalar. -/
public def move (k : Fin 6) (j : Fin 3) (v : Flags k) : Flags k :=
  let w := raw j (reprRow k v)
  key k w.1 w.2

private lemma move_key (k : Fin 6) (j : Fin 3) (c d : F) (hn : (c, d) ≠ 0) :
    move k j (key k c d) = key k (raw j (c,d)).1 (raw j (c,d)).2 := by
  obtain ⟨u,hu,h⟩ := normalize_spec k c d hn
  let r := reprRow k (key k c d)
  have h' : raw j (c,d)=(u*(raw j r).1,u*(raw j r).2) := by
    change (c,d)=(u*r.1,u*r.2) at h
    rw [h]; fin_cases j <;> simp [raw]; all_goals ring
  rw [h',key_scale _ _ _ _ hu]; rfl

private def width (j : Fin 3) : ℕ := ![2,3,37] j
private def fixed (k : Fin 6) (j : Fin 3) : ℕ :=
  ![![0,18,0,6,0,2] k, ![0,0,12,6,4,2] k, sheets k] j

private lemma primes (j : Fin 3) : (width j).Prime := by revert j; decide

private lemma move_period (k : Fin 6) (j : Fin 3) : (move k j)^[width j]=id := by
  funext v
  let r := reprRow k v
  have compat (n : ℕ) : (move k j)^[n] v = key k (((raw j)^[n]) r).1 (((raw j)^[n]) r).2 := by
    induction n with
    | zero => exact (roundTrip k v).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      apply move_key
      have inv (w : F × F) (h : w≠0) : raw j w≠0 := by
        fin_cases j <;> simp_all [Prod.ext_iff,raw] <;> tauto
      clear ih
      induction n with
      | zero => exact repr_ne k v
      | succ n hh => rw [Function.iterate_succ_apply']; exact inv _ hh
  have cusp (n : ℕ) : ((raw 2)^[n]) r=(r.1,r.2+n*r.1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [raw,Nat.cast_succ]; ring
  have neg : key k (-r.1) (-r.2)=v := by
    have u : (-1:F)^(36/sheets k)=1 := (by decide +kernel : ∀ k, (-1:F)^(36/sheets k)=1) k
    simpa only [neg_one_mul] using (key_scale k r.1 r.2 (-1) u).trans (roundTrip k v)
  rw [compat]; fin_cases j
  · simpa [width,Function.iterate_succ_apply',raw] using neg
  · simpa [width,Function.iterate_succ_apply',raw,show -r.1-(r.2-r.1) = -r.2 by ring] using neg
  · change key k (((raw 2)^[37]) r).1 (((raw 2)^[37]) r).2=v
    rw [cusp]; simpa [show (37:F)=0 from rfl] using roundTrip k v

private def perm (k : Fin 6) (j : Fin 3) : Equiv.Perm (Flags k) where
  toFun := move k j
  invFun := (move k j)^[width j-1]
  left_inv v := by
    have h := congrFun (move_period k j) v
    rw [← Nat.sub_add_cancel (primes j).pos, Function.iterate_succ_apply] at h; exact h
  right_inv v := by
    have h := congrFun (move_period k j) v
    rw [← Nat.sub_add_cancel (primes j).pos,Function.iterate_succ_apply'] at h; exact h

private lemma fixed_count : ∀ k j,
    (Finset.univ.filter (fun v : Flags k => move k j v=v)).card=fixed k j := by
  decide +kernel

private lemma cycle_count (k : Fin 6) (j : Fin 3) :
    (perm k j).cycleType = Multiset.replicate ((38*sheets k-fixed k j)/width j) (width j) ∧
      Fintype.card (Function.fixedPoints (perm k j))=fixed k j := by
  let σ := perm k j
  let p := width j
  have factP : Fact p.Prime := ⟨primes j⟩
  have hp : σ^p=1 := by
    apply Equiv.ext; intro v; change (σ^p) v=v
    rw [Equiv.Perm.coe_pow]; exact congrFun (move_period k j) v
  have h := Equiv.Perm.cycleType_of_pow_prime_eq_one hp
  have fc : Fintype.card (Function.fixedPoints σ)=fixed k j := by
    refine (Fintype.card_of_subtype
      (Finset.univ.filter (fun v : Flags k => move k j v=v)) ?_).trans (fixed_count k j)
    intro v; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
  have card : Fintype.card (Flags k)=38*sheets k := by simp [Flags]
  have sum := σ.sum_cycleType_le
  have levels := σ.card_fixedPoints
  rw [fc,card] at levels
  rw [card] at sum
  have H : σ.cycleType.sum=38*sheets k-fixed k j := by omega
  conv_lhs at H => rw [h]; simp
  refine ⟨?_,fc⟩
  have he : σ.cycleType.card=(38*sheets k-fixed k j)/width j := by
    rw [←H]; exact (Nat.mul_div_cancel _ (primes j).pos).symm
  exact h.trans (congrArg (fun n => Multiset.replicate n p) he)

/-- Right multipliers for the two elliptic branch permutations and the cusp permutation. -/
public def generator : Fin 3 → SL(2,ℤ) :=
  ![⟨!![0,-1;1,0],by decide⟩,⟨!![0,-1;1,1],by decide⟩,⟨!![1,1;0,1],by decide⟩]

private lemma equivariant (k : Fin 6) (j : Fin 3) (A : SL(2, ℤ)) :
    move k j (idx k A)=idx k (A*generator j) := by
  rw [idx,move_key _ _ _ _ (nonzero A)]
  change _ = key k (((A : Matrix (Fin 2) (Fin 2) ℤ) * (generator j : Matrix (Fin 2) (Fin 2) ℤ)) 1 0)
    (((A : Matrix (Fin 2) (Fin 2) ℤ) * (generator j : Matrix (Fin 2) (Fin 2) ℤ)) 1 1)
  fin_cases j <;> simp [raw,generator,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg,add_comm]

private lemma subgroup_count (k : Fin 6) : Nat.card (scalars k)=36/sheets k := by
  let W := {u : (ZMod 37)ˣ // u^(36/sheets k)=1}
  change Nat.card W=_
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ k, Fintype.card {u : (ZMod 37)ˣ // u^(36/sheets k)=1}=36/sheets k) k

private lemma exhaustive (H : Subgroup Fˣ) (hn : (-1 : Fˣ) ∈ H) : ∃! j, H = scalars j := by
  have even : 2 ∣ Nat.card H := by
    let a : H := ⟨-1,hn⟩
    have ha : orderOf a=2 := by
      apply orderOf_eq_prime (by apply Subtype.ext; simp [a])
      exact fun h => (by decide : (-1:Fˣ)≠1) (congrArg Subtype.val h)
    exact ha ▸ orderOf_dvd_natCard a
  have dvd := H.card_subgroup_dvd_card
  have card : Nat.card Fˣ=36 := by rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  rw [card] at dvd
  have le := Nat.le_of_dvd (by decide : 0<36) dvd
  have choices : ∃! j, Nat.card H=36/sheets j := by
    have table : ∀ n : Fin 37, 2∣n.val → n.val∣36 →
        ∃ j : Fin 6, n.val=36/sheets j ∧ ∀ t : Fin 6, n.val=36/sheets t → t=j := by decide +kernel
    obtain ⟨j,hj,uniq⟩ := table ⟨Nat.card H,Nat.lt_succ_of_le le⟩ even dvd
    exact ⟨j,hj,uniq⟩
  simpa only [IsCyclic.subgroup_eq_iff_card_eq,subgroup_count] using choices

end DiamondThirtySeven

open DiamondThirtySeven in
/-- **The six intermediate modular coset covers at level thirty-seven.**
Between the curves for Γ₁(37) and Γ₀(37), let the diamond subgroup have order
one, two, three, six, nine or eighteen after identifying the two signs. Write n for its index
in the diamond group of order eighteen. The corresponding modular dessin has degree 38n.
Translation has n fixed points and n cycles of length thirty-seven. The order-two generator
has 2n fixed points if the subgroup order is even, and none otherwise; the order-three
generator has 2n fixed points if three divides the subgroup order, and none otherwise.
All remaining cycles of each elliptic generator have its full order. The six genera are
40, 16, 10, 4, 4 and 2, respectively. The two genus-four covers have different degrees.

Source: Kenneth Ribet and William Stein, *Lectures on Modular Forms and Hecke Operators* (2017),
[§§10.1–10.4, pp. 83–86](https://wstein.org/books/ribet-stein/main.pdf#page=92).
The text computes the genus at level zero for the prime thirty-seven. The intermediate-cover
profiles are derived from the congruence coset action. -/
public theorem the_six_intermediate_modular_coset_covers_at_level_thirty_seven :
    (∀ H : Subgroup (ZMod 37)ˣ, -1∈H → ∃! k, H=scalars k) ∧
    ∀ (k : Fin 6), let n := sheets k
      Nat.card (scalars k)=36/n ∧ Nat.card (Cosets k)=38*n ∧
      ∃ (E : Cosets k ≃ Flags k) (π : Fin 3 → Equiv.Perm (Flags k)),
        (∀ j (A : SL(2,ℤ)), π j (E (Quotient.mk _ A))=E (Quotient.mk _ (A*generator j))) ∧
        (∀ j, let p := ![2,3,37] j
              let f := ![if 2∣18/n then 2*n else 0, if 3∣18/n then 2*n else 0, n] j
              Nat.card (Function.fixedPoints (π j))=f ∧
                (π j).cycleType = Multiset.replicate ((38*n-f)/p) p) ∧
        (2:ℤ)-2*(![40,16,10,4,4,2] k : ℤ)=
          (∑ j : Fin 3, ((π j).cycleType.card +
            Nat.card (Function.fixedPoints (π j)) : ℕ))-(38*n:ℤ) := by
  refine ⟨exhaustive,fun k => ⟨subgroup_count k,
    (Nat.card_congr (cosetEquiv k)).trans (by simp [Flags]),
    cosetEquiv k,perm k,equivariant k,?_,?_⟩⟩
  · intro j; dsimp only
    have eq := (by decide +kernel : ∀ (k : Fin 6) (j : Fin 3), fixed k j=
      ![if 2∣18/sheets k then 2*sheets k else 0,
        if 3∣18/sheets k then 2*sheets k else 0,sheets k] j) k j
    rw [←eq,Nat.card_eq_fintype_card]; exact ⟨(cycle_count k j).2,(cycle_count k j).1⟩
  · simp_rw [(cycle_count k _).1,Multiset.card_replicate,
      Nat.card_eq_fintype_card,(cycle_count k _).2]
    revert k; decide +kernel

end MetaMathlibExt
