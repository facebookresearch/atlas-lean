/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Sieve

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
open MeasureTheory
namespace Smooth
open Average
variable {x : Space}
namespace Sieve
open Grid
variable {b c q : ℤ} {X Y T : ℝ}
variable {D : ℕ}
open Cusp
open Tiles
variable {R I J K L M N A H Z ε η C P : ℝ}
namespace Density

def AllowedBase (D : ℕ) (s : Spine) := rel D s.r (s.l*s.m*s.n) ∧
    rel D (s.i*s.l) (s.j*s.m) ∧ rel D (s.i*s.l) (s.k*s.n) ∧ rel D (s.j*s.m) (s.k*s.n)

private lemma allow_good (D : ℕ) (hs : Good s) : AllowedBase D s :=
  ⟨rel_of _ hs.cop,rel_of _ hs.ab,rel_of _ hs.ac,rel_of _ hs.bc⟩

private lemma rel.mono {F : ℕ} (h : rel F a b) (hd : D ≤ F) : rel D a b :=
  fun l hl hle => h l hl (hle.trans hd)

private lemma extend_sq {i j l m : ℤ} (h : rel D (i * l) (j * m)) : rel D (i*l^2) (j*m^2) := by
  intro p hp hle he hf
  have h' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have aux {x y : ℤ} (he : (p:ℤ) ∣ x*y^2) : (p:ℤ) ∣ x*y := by
    rcases h'.dvd_or_dvd he with hx|hy
    · exact dvd_mul_of_dvd_left hx _
    · exact dvd_mul_of_dvd_right (h'.dvd_of_dvd_pow hy) _
  exact h p hp hle (aux he) (aux hf)

private lemma bezout_mod (h : rel D a b) : ∃ x y : ℤ, a*x + b*y ≡ 1 [ZMOD modulus D] := by
  have hcop : IsRelPrime (modulus D) (gcd a b) := by
    by_contra hn
    have hrel : rel D (modulus D) (gcd a b) := by
      intro l hl he _ hd
      exact h l hl he (hd.trans (gcd_dvd_left _ _)) (hd.trans (gcd_dvd_right _ _))
    obtain ⟨l,hl,hle,hf,_⟩ := rel_bad (mod_pos D) hrel hn
    exact hle.not_ge (hl.dvd_factorial.mp (Int.natCast_dvd_natCast.mp hf))
  let m := modulus D
  let g := gcd a b
  have eq : 1 = m*m.gcdA g + g*m.gcdB g := by
    have hb := Int.gcd_eq_gcd_ab m g
    rw [Int.coe_gcd,gcd_greatest (one_dvd m) (one_dvd g)
      (fun _ hx hy => (hcop hx hy).dvd),normalize_one] at hb
    exact hb
  have e : g = a*a.gcdA b + b*a.gcdB b := (Int.coe_gcd a b).symm.trans (Int.gcd_eq_gcd_ab _ _)
  refine ⟨a.gcdA b * m.gcdB g,a.gcdB b * m.gcdB g,Int.modEq_iff_dvd.mpr ⟨m.gcdA g,?_⟩⟩
  change 1 - _ = m * _
  linear_combination eq + m.gcdB g * e

noncomputable def solutions (D : ℕ) (p : Frame) : Finset Residue :=
  (mods (modulus D) ×ˢ mods (modulus D) ×ˢ mods (modulus D)).filter fun r =>
    p.a*r.1 + p.b*r.2.1 + p.c*r.2.2 ≡ p.q [ZMOD modulus D]

private lemma reduce (m x : ℤ) : x%m ≡ x [ZMOD m] := by simp [Int.ModEq]

private lemma surjective_linear (h : rel D p.a p.b) :
    (modulus D:ℝ)^2 ≤ ((solutions D p).card:ℝ) := by
  obtain ⟨u,v,hu⟩ := bezout_mod h
  let m := modulus D
  let f := fun z : Pair =>
    ((u*(p.q-p.c*z.2)+p.b*z.1)%m,(v*(p.q-p.c*z.2)-p.a*z.1)%m,z.2)
  have hmem : ∀ z ∈ mods m ×ˢ mods m, f z ∈ solutions D p := by
    intro z hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_mods (mod_pos D) _,
      mem_product.mpr ⟨mem_mods (mod_pos D) _,(mem_product.mp hz).2⟩⟩,?_⟩
    let t := p.q-p.c*z.2
    apply ((((reduce m (u*t+p.b*z.1)).mul_left p.a).add
      ((reduce m (v*t-p.a*z.1)).mul_left p.b)).add_right (p.c*z.2)).trans
    rw [show p.a*(u*t+p.b*z.1)+p.b*(v*t-p.a*z.1) = (p.a*u+p.b*v)*t by ring]
    convert ((hu.mul_right t).add_right (p.c*z.2)) using 1
    dsimp [t]; ring
  have inj : Set.InjOn f (↑(mods m ×ˢ mods m) : Set Pair) := by
    intro z hz w hw he
    obtain ⟨h1,h2,hz'⟩ := (show (f z).1 = (f w).1 ∧ (f z).2.1 = (f w).2.1 ∧ (f z).2.2 = (f w).2.2
        from
      ⟨congrArg Prod.fst he,congrArg (fun t => t.2.1) he,congrArg (fun t => t.2.2) he⟩)
    dsimp [f] at h1 h2 hz'
    rw [hz'] at h1 h2
    have h₁ : m ∣ p.b*(z.1-w.1) := by
      have e := Int.modEq_iff_dvd.mp (show _ ≡ _ [ZMOD m] from Eq.symm h1)
      convert e using 1;ring
    have h₂ : m ∣ p.a*(z.1-w.1) := by
      have e := Int.modEq_iff_dvd.mp (show _ ≡ _ [ZMOD m] from h2)
      convert e using 1;ring
    refine Prod.ext (eq_mods (mem_product.mp hz).1 (mem_product.mp hw).1 ?_) hz'
    convert dvd_add (dvd_mul_of_dvd_right hu.dvd (z.1-w.1))
      (dvd_add (dvd_mul_of_dvd_left h₂ u) (dvd_mul_of_dvd_left h₁ v)) using 1
    ring
  have hcard := card_le_card_of_injOn f hmem inj
  rw [card_product] at hcard
  have hcast : ((mods m).card:ℝ) = modulus D := by exact_mod_cast mods_card (mod_pos D)
  rw [sq,← hcast]; exact_mod_cast hcard

private lemma solution_inj (h : rel D p.a p.b) : ∃ f : Residue → Pair,
    Set.InjOn f (↑(solutions D p) : Set Residue) ∧
      ∀ r ∈ solutions D p, (f r).1 ∈ mods (modulus D) ∧ (f r).2 = r.2.2 ∧ r.2.2 ∈ mods (modulus
          D) := by
  obtain ⟨u,v,hbez⟩ := bezout_mod h
  let m := modulus D
  let f := fun r : Residue => ((v*r.1-u*r.2.1)%m,r.2.2)
  refine ⟨f,?_,fun r hr => ⟨mem_mods (mod_pos D) _,rfl,
    (mem_product.mp (mem_product.mp (mem_filter.mp hr).1).2).2⟩⟩
  intro r hr s hs e
  obtain ⟨mr,ar⟩ := mem_filter.mp hr
  obtain ⟨ms,as'⟩ := mem_filter.mp hs
  simp only [mem_product] at mr ms
  obtain ⟨he,hz⟩ := Prod.mk.inj e
  have he' : m ∣ (v*r.1-u*r.2.1)-(v*s.1-u*s.2.1) :=
    Int.modEq_iff_dvd.mp (show v*s.1-u*s.2.1 ≡ v*r.1-u*r.2.1 [ZMOD m] from he.symm)
  have hlin := dvd_sub as'.dvd ar.dvd
  rw [hz] at hlin
  refine Prod.ext (eq_mods mr.1 ms.1 ?_) (Prod.ext (eq_mods mr.2.1 ms.2.1 ?_) hz)
  · convert dvd_add (dvd_add (dvd_mul_of_dvd_right hlin u) (dvd_mul_of_dvd_right he' p.b))
      (dvd_mul_of_dvd_right hbez.dvd (r.1-s.1)) using 1
    ring
  · convert dvd_add (dvd_sub (dvd_mul_of_dvd_right hlin v) (dvd_mul_of_dvd_right he' p.a))
      (dvd_mul_of_dvd_right hbez.dvd (r.2.1-s.2.1)) using 1
    ring

private lemma mod_mult_count {m l : ℤ} (hm : 0 < m) (hl : 0 < l) (hd : l ∣ m) :
    (({i ∈ mods m | l ∣ i}.card):ℝ) = (m:ℝ)/l := by
  obtain ⟨k,hk⟩ := hd
  subst m
  have h0 := Int.pos_of_mul_pos_right hm hl
  have e : {i ∈ mods (l*k) | l ∣ i} = (mods k).image (l * ·) := by
    ext x
    simp only [mem_filter,mods,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨ha,hb⟩,y,rfl⟩
      exact ⟨y,⟨nonneg_of_mul_nonneg_right ha hl,(mul_lt_mul_iff_right₀ hl).mp hb⟩,rfl⟩
    · rintro ⟨y,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨mul_nonneg hl.le ha,mul_lt_mul_of_pos_left hb hl⟩,dvd_mul_right _ _⟩
  rw [e,card_image_of_injective _ (mul_right_injective₀ hl.ne'),Int.cast_mul,
    mul_div_cancel_left₀ _ (by positivity : (l:ℝ)≠0)]
  exact_mod_cast mods_card h0

private lemma solution_price {l : ℕ} (h : rel D p.a p.b) (hl : l.Prime) (hd : l ≤ D) :
    (({r ∈ solutions D p | (l:ℤ) ∣ r.2.2}.card):ℝ) ≤ (modulus D:ℝ)^2 / l := by
  obtain ⟨f,hf,hm⟩ := solution_inj h
  have hcard : {r ∈ solutions D p | (l:ℤ) ∣ r.2.2}.card ≤
      (mods (modulus D) ×ˢ {i ∈ mods (modulus D) | (l:ℤ) ∣ i}).card := by
    apply card_le_card_of_injOn f _ (hf.mono (show (↑(Finset.filter _ (solutions D p)) : Set
        Residue) ⊆
      ↑(solutions D p) from fun _ hx => (mem_filter.mp hx).1))
    intro r hr
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    obtain ⟨hu,he,hv⟩ := hm _ hr
    exact mem_product.mpr ⟨hu,by rw [he]; exact mem_filter.mpr ⟨hv,h⟩⟩
  apply (Nat.cast_le.mpr hcard).trans
  rw [card_product,Nat.cast_mul,mod_mult_count (mod_pos D)
      (by exact_mod_cast hl.pos) (mod_dvd hl hd),
    show ((mods (modulus
        D)).card:ℝ) = modulus D by exact_mod_cast mods_card (mod_pos D),Int.cast_natCast]
  exact le_of_eq (by ring)

private lemma perm_solution (r : Residue) (hr : r ∈ solutions D p) : perm r ∈ solutions D (cycleP
    p) := by
  obtain ⟨h,ha⟩ := mem_filter.mp hr
  obtain ⟨x,y,z⟩ := (show r.1 ∈ mods (modulus D) ∧ r.2.1 ∈ mods (modulus D) ∧
      r.2.2 ∈ mods (modulus D) by simpa only [mem_product] using h)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨y,mem_product.mpr ⟨z,x⟩⟩,?_⟩
  dsimp [cycleP,perm]
  rw [add_comm,← add_assoc]; exact ha

private lemma div_price {l : ℕ} (hab : rel D p.a p.b) (hbc : rel D p.b p.c) (hca : rel D p.c p.a)
    (hl : l.Prime) (hd : l ≤ D) :
    (({r ∈ solutions D p | (l:ℤ) ∣ r.1*r.2.1*r.2.2}.card):ℝ) ≤ 3*(modulus D:ℝ)^2 / l := by
  let P (r : Residue) := (l:ℤ) ∣ r.1
  let Q (r : Residue) := (l:ℤ) ∣ r.2.1
  let R (r : Residue) := (l:ℤ) ∣ r.2.2
  let S := {r ∈ solutions D p | (l:ℤ) ∣ r.1*r.2.1*r.2.2}
  have hi : Function.Injective perm := Function.LeftInverse.injective
    (show Function.LeftInverse (fun s => perm (perm s)) perm from fun _ => rfl)
  have hp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  let F := fun (u : Frame) => {r ∈ solutions D u | (l:ℤ) ∣ r.2.2}
  have hsub : S ⊆ ((solutions D p).filter P ∪ (solutions D p).filter Q) ∪ F p := by
    intro r hr
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    simp only [mem_union,mem_filter,F,hr,true_and]
    exact (hp.dvd_or_dvd h).imp_left hp.dvd_or_dvd
  have h1 : ((solutions D p).filter P).card ≤ (F (cycleP p)).card := by
    apply card_le_card_of_injOn perm _ hi.injOn
    intro r hr
    exact mem_filter.mpr ⟨perm_solution _ (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
  have h2 : ((solutions D p).filter Q).card ≤ (F (cycleP (cycleP p))).card := by
    apply card_le_card_of_injOn (perm ∘ perm) _ (hi.comp hi).injOn
    intro r hr
    exact mem_filter.mpr ⟨perm_solution _ (perm_solution _ (mem_filter.mp hr).1),(mem_filter.mp
        hr).2⟩
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) _))
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_add,Nat.cast_add]
  apply (add_le_add (add_le_add (solution_price (p := cycleP p) hbc hl hd)
    (solution_price (p := cycleP (cycleP p)) hca hl hd)) (solution_price hab hl hd)).trans
  exact le_of_eq (by ring)

noncomputable def smallDiv (K D : ℕ) (x : ℤ) : Finset ℕ :=
  (Ioc K D).filter fun i : ℕ => i.Prime ∧ (i:ℤ) ∣ x

noncomputable def penalty (K D : ℕ) (x : ℤ) := ∑ l ∈ smallDiv K D x, ((l:ℝ)⁻¹)

private lemma penalty_pos (K D : ℕ) (x : ℤ) : 0 ≤ penalty K D x := by unfold penalty; positivity

private lemma frame_id (s : Spine) : s.frame.q^2 = s.frame.d*(s.frame.a*s.frame.b*s.frame.c) := by
  dsimp [Spine.frame]; ring

open Classical in
private lemma lost_class {K : ℕ} (hK : ∀ l : ℕ, l.Prime → l ≤ K → ¬(l:ℤ) ∣ p.q)
    (hkey : p.q^2 = p.d*(p.a*p.b*p.c)) (r : Residue) (hr : r ∈ solutions D p)
    (hn : r ∉ packets D p) : ∃ l ∈ smallDiv K D p.q, (l:ℤ) ∣ r.1*r.2.1*r.2.2 := by
  by_contra hf
  have aux {x y : ℤ} (hx : x ∣ p.q^2) (hy : y ∣ r.1*r.2.1*r.2.2) : rel D x y := by
    intro l hl hd ex ey
    have hl' : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have el := hl'.dvd_of_dvd_pow (ex.trans hx)
    have hk : K < l := lt_of_not_ge fun h => hK l hl h el
    exact hf ⟨l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk,hd⟩,hl,el⟩,ey.trans hy⟩
  obtain ⟨h,e⟩ := mem_filter.mp hr
  apply hn
  apply mem_filter.mpr
  refine ⟨h,e,aux ?_ dvd_rfl,aux ?_ ?_,aux ?_ ?_,aux ?_ (dvd_mul_right _ _)⟩
  · rw [hkey]; exact dvd_mul_right _ _
  · rw [hkey]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · rw [mul_assoc]; exact dvd_mul_left _ _
  · rw [hkey]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [mul_right_comm]; exact dvd_mul_right _ _
  · rw [hkey]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private lemma ratio_lower {K F : ℕ} (hK : ∀ l : ℕ, l.Prime → l ≤ K → ¬(l:ℤ) ∣ s.frame.q)
    (hf : AllowedBase F s) (hD : D ≤ F) :
    1 - 3*penalty K D s.frame.q ≤ ratio D s.frame := by
  let p := s.frame
  have hab : rel D p.a p.b := extend_sq (rel.mono hf.2.1 hD)
  have hbc : rel D p.b p.c := extend_sq (rel.mono hf.2.2.2 hD)
  have hac : rel D p.a p.c := extend_sq (rel.mono hf.2.2.1 hD)
  have hca : rel D p.c p.a := fun l hl hd ex ey => hac _ hl hd ey ex
  let V := smallDiv K D p.q
  let E := fun l : ℕ => {r ∈ solutions D p | (l:ℤ) ∣ r.1*r.2.1*r.2.2}
  have hsub : solutions D p ⊆ packets D p ∪ V.biUnion E := by
    intro r hr
    by_cases he : r ∈ packets D p
    · exact mem_union_left _ he
    obtain ⟨l,hl,hd⟩ := lost_class hK (frame_id s) r hr he
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hr,hd⟩⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hle' : (modulus D:ℝ)^2 ≤ ((packets D p).card:ℝ) + ∑ l ∈ V, ((E l).card:ℝ) :=
    (surjective_linear hab).trans (by exact_mod_cast hle)
  have hu : ∑ l ∈ V, ((E l).card:ℝ) ≤ 3*(modulus D:ℝ)^2*penalty K D p.q := by
    unfold penalty; rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hi
    rw [← div_eq_mul_inv]
    exact div_price hab hbc hca hl (mem_Ioc.mp hi).2
  have hm : (0:ℝ) < modulus D := by exact_mod_cast mod_pos D
  have hv := penalty_pos K D p.q
  change 1-3*penalty K D p.q ≤ ratio D p
  apply le_min (by linarith)
  rw [le_div_iff₀ (by positivity)]
  linarith

abbrev Ix := Fin 7
abbrev Tup := Ix → ℤ
abbrev RVec := Ix → ℝ

def encode (z : Tup) : Spine := ⟨z 0,z 1,z 2,z 3,z 4,z 5,z 6⟩

def decode (s : Spine) : Tup := ![s.r,s.i,s.j,s.k,s.l,s.m,s.n]

private lemma encode_inj : Function.Injective encode := by
  apply Function.LeftInverse.injective (g := decode)
  intro z; funext i; fin_cases i <;> rfl

private lemma q_eq (z : Tup) : (encode z).frame.q = ∏ i, z i := by
  simp only [encode,Spine.frame,Fin.prod_univ_succ]
  change z 0 * (z 1 * z 4 * (z 2 * z 5) * (z 3 * z 6)) =
    z 0 * (z 1 * (z 2 * (z 3 * (z 4 * (z 5 * (z 6 * ∏ i : Fin 0, z
        i.succ.succ.succ.succ.succ.succ.succ))))))
  simp only [Finset.univ_eq_empty,prod_empty]; ring

private lemma prime_hits {l : ℕ} (hl : l.Prime) (z : Tup) :
    (l:ℤ) ∣ (encode z).frame.q ↔ ∃ i, (l:ℤ) ∣ z i := by
  have hp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  have h (s : Finset Ix) : (l:ℤ) ∣ ∏ i ∈ s, z i ↔ ∃ i ∈ s, (l:ℤ) ∣ z i := by
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert x s hx ih => simp only [prod_insert hx,hp.dvd_mul,ih,exists_mem_insert]
  simpa [q_eq] using h univ

def collide (l : ℕ) (z : Tup) := ∃ i j, i ≠ j ∧ (l:ℤ) ∣ z i ∧ (l:ℤ) ∣ z j

private lemma cases_collide {l : ℕ} (hl : l.Prime) {z : Tup}
    (h : ((l : ℤ) ∣ z 0 ∧ (l : ℤ) ∣ z 4 * z 5 * z 6) ∨
      ((l : ℤ) ∣ z 1 * z 4 ∧ (l : ℤ) ∣ z 2 * z 5) ∨
      ((l : ℤ) ∣ z 1 * z 4 ∧ (l : ℤ) ∣ z 3 * z 6) ∨
      ((l : ℤ) ∣ z 2 * z 5 ∧ (l : ℤ) ∣ z 3 * z 6)) : collide l z := by
  have hp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  simp only [hp.dvd_mul] at h
  rcases h with ⟨h,h|h⟩|⟨h|h,h'|h'⟩|⟨h|h,h'|h'⟩|⟨h|h,h'|h'⟩
  · rename_i e; rcases h with h|h
    · exact ⟨0,4,by decide,e,h⟩
    · exact ⟨0,5,by decide,e,h⟩
  · rename_i e; exact ⟨0,6,by decide,e,h⟩
  all_goals exact ⟨_,_,by decide,h,h'⟩

private lemma not_allowed {P : ℕ} {z : Tup} (h : ¬AllowedBase P (encode z)) :
    ∃ l : ℕ, l.Prime ∧ l ≤ P ∧ collide l z := by
  by_contra hn
  apply h
  refine ⟨?_,?_,?_,?_⟩
  all_goals intro l hl hp hu hv
  · exact hn ⟨l,hl,hp,cases_collide hl (Or.inl ⟨hu,hv⟩)⟩
  · exact hn ⟨l,hl,hp,cases_collide hl (Or.inr (Or.inl ⟨hu,hv⟩))⟩
  · exact hn ⟨l,hl,hp,cases_collide hl (Or.inr (Or.inr (Or.inl ⟨hu,hv⟩)))⟩
  · exact hn ⟨l,hl,hp,cases_collide hl (Or.inr (Or.inr (Or.inr ⟨hu,hv⟩)))⟩

private lemma collide_large {P : ℕ} {z : Tup} (hz : ∀ i, 0 < z i)
    (ha : AllowedBase P (encode z)) (hg : ¬Good (encode z)) :
    ∃ l : ℕ, l.Prime ∧ P < l ∧ collide l z := by
  have h1 := hz 1
  have h2 := hz 2
  have h4 := hz 4
  have h5 := hz 5
  obtain ⟨a,b,c,d⟩ := ha
  by_cases h : IsRelPrime (z 0) (z 4*z 5*z 6)
  · by_cases i : IsRelPrime (z 1*z 4) (z 2*z 5)
    · by_cases j : IsRelPrime (z 1*z 4) (z 3*z 6)
      · obtain ⟨l,hl,hk,hx,hy⟩ := rel_bad (mul_pos h2 h5) d (fun k =>
          hg ⟨hz 0,hz 1,hz 2,hz 3,hz 4,hz 5,hz 6,h,i,j,k⟩)
        exact ⟨l,hl,hk,cases_collide hl (Or.inr (Or.inr (Or.inr ⟨hx,hy⟩)))⟩
      · obtain ⟨l,hl,hk,hx,hy⟩ := rel_bad (mul_pos h1 h4) c j
        exact ⟨l,hl,hk,cases_collide hl (Or.inr (Or.inr (Or.inl ⟨hx,hy⟩)))⟩
    · obtain ⟨l,hl,hk,hx,hy⟩ := rel_bad (mul_pos h1 h4) b i
      exact ⟨l,hl,hk,cases_collide hl (Or.inr (Or.inl ⟨hx,hy⟩))⟩
  · obtain ⟨l,hl,hk,hx,hy⟩ := rel_bad (hz 0) a h
    exact ⟨l,hl,hk,cases_collide hl (Or.inl ⟨hx,hy⟩)⟩

variable {V : Ix → Finset ℤ} {W : RVec}

structure Sparse (V : Ix → Finset ℤ) (W : RVec) (l : ℕ) : Prop where
  nn : ∀ i, 0 ≤ W i
  size : ∀ i, ((V i).card:ℝ) ≤ W i
  count : ∀ i, (({x ∈ V i | (l:ℤ) ∣ x}).card:ℝ) ≤ W i * (l:ℝ)⁻¹

private lemma restrict_bound {l : ℕ} (h : Sparse V W l) (K : Finset Ix) :
    (({z ∈ Fintype.piFinset V | ∀ i ∈ K, (l:ℤ) ∣ z i}).card:ℝ) ≤
      (∏ i, W i) * (l:ℝ)⁻¹^K.card := by
  let V' (i : Ix) := if i ∈ K then {x ∈ V i | (l:ℤ) ∣ x} else V i
  have hs : {z ∈ Fintype.piFinset V | ∀ i ∈ K, (l:ℤ) ∣ z i} ⊆ Fintype.piFinset V' := by
    intro z hz
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have hv := Fintype.mem_piFinset.mp hz i
    unfold V'; split
    · exact mem_filter.mpr ⟨hv,hk i (by assumption)⟩
    · exact hv
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ i, W i * (if i ∈ K then (l:ℝ)⁻¹ else 1) := by
      apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
      intro i _
      by_cases hi : i ∈ K
      · simpa [V',hi] using h.count i
      · simpa [V',hi] using h.size i
    _ = _ := by rw [prod_mul_distrib,← prod_filter]; simp

private lemma card_cover {α β : Type} (S : Finset α) (I : Finset β)
    (F : β → Finset α) (h : ∀ x ∈ S, ∃ i ∈ I, x ∈ F i) {v : β → ℝ}
    (hb : ∀ i ∈ I, ((F i).card : ℝ) ≤ v i) : (S.card:ℝ) ≤ ∑ i ∈ I, v i := by
  classical
  have hs : S ⊆ I.biUnion F := fun x hx => mem_biUnion.mpr (h x hx)
  have hi := (card_le_card hs).trans card_biUnion_le
  apply (Nat.cast_le.mpr hi).trans
  rw [Nat.cast_sum]; exact sum_le_sum hb

open Classical in
private lemma card_collide {l : ℕ} (h : Sparse V W l) :
    (({z ∈ Fintype.piFinset V | collide l z}).card:ℝ) ≤ 49*(∏ i, W i)*(l:ℝ)⁻¹^2 := by
  let F := fun p : Ix × Ix => if p.1 = p.2 then (∅ : Finset Tup) else
    {z ∈ Fintype.piFinset V | ∀ i ∈ ({p.1,p.2} : Finset Ix), (l:ℤ) ∣ z i}
  have hv : 0 ≤ ∏ i, W i := prod_nonneg fun _ _ => h.nn _
  apply le_trans (card_cover _ univ F ?_ (v := fun _ => (∏ i, W i)*(l:ℝ)⁻¹^2) ?_)
  · simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Ix]
    norm_num; apply le_of_eq; ring
  · intro z hz
    obtain ⟨hz,i,j,ne,hi,hj⟩ := mem_filter.mp hz
    refine ⟨(i,j),mem_univ _,?_⟩
    simp [F,ne,hz,hi,hj]
  · rintro ⟨i,j⟩ _
    by_cases e : i=j
    · simp [F,e]; positivity
    · simpa [F,e] using restrict_bound h {i,j}

private lemma card_hit {l : ℕ} (hl : l.Prime) (h : Sparse V W l) :
    (({z ∈ Fintype.piFinset V | (l:ℤ) ∣ (encode z).frame.q}).card:ℝ) ≤ 7*(∏ i, W i)*(l:ℝ)⁻¹ := by
  let F := fun i : Ix => {z ∈ Fintype.piFinset V | (l:ℤ) ∣ z i}
  apply le_trans (card_cover _ univ F ?_ (v := fun _ => (∏ i, W i)*(l:ℝ)⁻¹) ?_)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Ix]
    push_cast; apply le_of_eq; ring
  · intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨i,hi⟩ := (prime_hits hl z).mp hd
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨hz,hi⟩⟩
  · intro i _; simpa [F] using restrict_bound h {i}

open Classical in
noncomputable def collisions (V : Ix → Finset ℤ) (K : ℕ) :=
  (Fintype.piFinset V).filter fun z => ∃ l : ℕ, l.Prime ∧ K < l ∧ collide l z

open Classical in
private lemma collisions_cost {K : ℕ} (hk : 0 < K) (hw : ∀ i, 0 ≤ W i)
    (h : ∀ l : ℕ, l.Prime → K < l → Sparse V W l) :
    ((collisions V K).card:ℝ) ≤ 49 * (∏ i, W i) * (K:ℝ)⁻¹ := by
  let S := collisions V K
  have he : ∀ z ∈ S, ∃ l : ℕ, l.Prime ∧ K < l ∧ collide l z := fun _ hz => (mem_filter.mp hz).2
  choose! f hf hk' hc using he
  let J := S.image f
  have hj (l) (hl : l ∈ J) : Nat.Prime l ∧ K < l := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact ⟨hf _ hz,hk' _ hz⟩
  let G := fun i : ℕ => {z ∈ Fintype.piFinset V | collide i z}
  apply le_trans (card_cover S J G (fun z hz => ⟨f z,mem_image_of_mem _ hz,
    mem_filter.mpr ⟨(mem_filter.mp hz).1,hc _ hz⟩⟩)
    (v := fun l => 49 * (∏ i, W i) * (l:ℝ)⁻¹^2) (fun l hl => card_collide (h l (hj l hl).1 (hj l
        hl).2)))
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (prod_nonneg (fun i _ => hw i)))
  apply le_trans _ (squares_tail (J.sup id) K hk)
  exact sum_le_sum_of_subset_of_nonneg (fun l hl => mem_Ioc.mpr ⟨(hj l hl).2,le_sup (f := id) hl⟩)
    (fun _ _ _ => by positivity)

open Classical in
noncomputable def density (F D : ℕ) (z : Tup) :=
  if AllowedBase F (encode z) then ratio D (encode z).frame else 0

open Classical in
private lemma density_unit (F D : ℕ) (z : Tup) : density F D z ∈ Set.Icc (0:ℝ) 1 := by
  unfold density; split
  · exact ratio_unit _ _
  · exact ⟨le_rfl,zero_le_one⟩

open Classical in
private lemma lower_weight {K F : ℕ} (hd : D ≤ F) {z : Tup}
    (hK : ∀ l : ℕ, l.Prime → l ≤ K → ¬(l:ℤ) ∣ (encode z).frame.q) :
    1 - density F D z ≤ ∑ l ∈ Ioc K F,
      ((if l.Prime ∧ collide l z then (1:ℝ) else 0) +
        if l.Prime ∧ (l:ℤ) ∣ (encode z).frame.q then 3*(l:ℝ)⁻¹ else 0) := by
  rw [sum_add_distrib]
  by_cases ha : AllowedBase F (encode z)
  · rw [density,ite_eq_left ha]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by split <;> norm_num)
    have hl := ratio_lower hK ha hd
    apply le_trans (b := 3*penalty K D (encode z).frame.q) (by linarith)
    unfold penalty smallDiv
    rw [mul_sum,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hd))
      (fun _ _ _ => by positivity)
  · rw [density,ite_eq_right ha,sub_zero]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by split <;> positivity)
    obtain ⟨l,hl,hf,hc⟩ := not_allowed ha
    obtain ⟨i,j,_,h1,_⟩ := (show collide l z from hc)
    have hk : K < l := lt_of_not_ge fun h => hK l hl h ((prime_hits hl z).mpr ⟨i,h1⟩)
    rw [← sum_filter]
    exact le_trans (by norm_num : (1:ℝ) ≤ 1)
      (single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk,hf⟩,⟨hl,hc⟩⟩))

open Classical in
private lemma density_loss {K F : ℕ} (hk : 0 < K) (hd : D ≤ F) (hw : ∀ i, 0 ≤ W i)
    (h : ∀ l : ℕ, l.Prime → l ∈ Ioc K F → Sparse V W l)
    (hK : ∀ z ∈ Fintype.piFinset V, ∀ l : ℕ, l.Prime → l ≤ K → ¬(l:ℤ) ∣ (encode z).frame.q) :
    ∑ z ∈ Fintype.piFinset V, (1-density F D z) ≤ 70 * (∏ i, W i) * (K:ℝ)⁻¹ := by
  have hn : 0 ≤ ∏ i, W i := prod_nonneg fun i _ => hw i
  apply (sum_le_sum fun z hz => lower_weight hd (hK z hz)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (squares_tail F K hk)
      (by positivity : 0 ≤ 70*(∏ i, W i)))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  by_cases hp : l.Prime
  · simp only [hp,true_and,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply (add_le_add (card_collide (h l hp hl))
      (mul_le_mul_of_nonneg_right (card_hit hp (h l hp hl)) (by positivity : 0 ≤ 3*(l:ℝ)⁻¹))).trans
    exact le_of_eq (by ring)
  · simp [hp]; positivity

noncomputable def choices (m n : ℤ) := (mods n).image (fun t => 1+m*t)

private lemma choices_card {m n : ℤ} (hm : 1 < m) (hn : 0 < n) :
    ((choices m n).card:ℝ) = n := by
  have h : Function.Injective (fun t => 1+m*t) := by
    intro i j he; exact mul_left_cancel₀ (by omega : m≠0) (add_left_cancel he)
  rw [choices,card_image_of_injective _ h]; exact_mod_cast mods_card hn

private lemma choices_sub {m n : ℤ} (hm : 1 < m) : choices m n ⊆ mods (m*n) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  have h : t+1 ≤ n := by omega
  have h1 := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ m)
  exact mem_Ico.mpr ⟨by nlinarith,by linarith⟩

private lemma choices_sparse {m n : ℤ} (hm : 1 < m) (hn : 0 < n) {l : ℕ} (hp : l.Prime)
    (hd : (l : ℤ) ∣ n) (hc : ¬(l:ℤ) ∣ m) :
    Sparse (fun _ => choices m n) (fun _ => (n:ℝ)) l := by
  have h0 : 0 < (l:ℤ) := by exact_mod_cast hp.pos
  have hp' : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  refine ⟨fun _ => by positivity, fun _ => (choices_card hm hn).le,fun _ => ?_⟩
  let S := {x ∈ choices m n | (l:ℤ) ∣ x}
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · change (S.card:ℝ) ≤ _; rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨t,ht,et⟩ := mem_image.mp h1
  let f := fun v : ℤ => (v-t)%n
  let g := fun y : ℤ => (y-1)/m
  have aux (y) (hy : y ∈ S) : g y ∈ mods n ∧ 1+m*g y = y := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    dsimp [g]; rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ (by omega : m ≠ 0)]
    exact ⟨hv,rfl⟩
  have hs : S.card ≤ {i ∈ mods n | (l:ℤ) ∣ i}.card := by
    apply card_le_card_of_injOn (fun y => f (g y))
    · intro y hy
      refine mem_filter.mpr ⟨mem_mods hn _,?_⟩
      have he : (l:ℤ) ∣ m*(g y-t) := by
        rw [mul_sub,← add_sub_add_left_eq_sub _ _ 1,(aux y hy).2,et]
        exact dvd_sub (mem_filter.mp hy).2 h2
      have hdiv := (hp'.dvd_or_dvd he).resolve_left hc
      change (l:ℤ) ∣ (g y-t)%n
      rw [Int.emod_def]
      exact dvd_sub hdiv (dvd_mul_of_dvd_left hd _)
    · intro y hy z hz he
      have hdv := Int.modEq_iff_dvd.mp (show g y - t ≡ g z - t [ZMOD n] from he)
      rw [sub_sub_sub_cancel_right] at hdv
      have e := eq_mods (aux z hz).1 (aux y hy).1 hdv
      exact (aux y hy).2.symm.trans ((congrArg (fun v => 1+m*v) e.symm).trans (aux z hz).2)
  apply (Nat.cast_le.mpr hs).trans
  rw [mod_mult_count hn h0 hd,Int.cast_natCast,div_eq_mul_inv]

noncomputable def pool (F : ℕ) := Fintype.piFinset (fun _ : Ix => mods (modulus F))
noncomputable def ave (F D : ℕ) := (∑ z ∈ pool F, density F D z) / (modulus F:ℝ)^7
noncomputable def lower (K : ℕ) := 1 / (2*(modulus K:ℝ)^7)

private lemma lower_pos (K : ℕ) : 0 < lower K := by
  have h := mod_pos K
  unfold lower; positivity

private lemma ave_lower {F K : ℕ} (hK : 140 ≤ K) (hF : K ≤ F) (hD : D ≤ F) : lower K ≤ ave F D := by
  let m := modulus K
  have hm : (1:ℤ) < m := by
    unfold m modulus
    exact_mod_cast (show 1 < K.factorial by have := Nat.self_le_factorial K; omega)
  have hdiv : m ∣ modulus F := Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial hF)
  obtain ⟨n,en⟩ := hdiv
  have hn := Int.pos_of_mul_pos_right (show 0 < m*n
      by rw [← en]; exact mod_pos F) (by omega : 0 < m)
  let V := fun _ : Ix => choices m n
  let U := Fintype.piFinset V
  have hs : U ⊆ pool F := by
    intro z hz
    apply Fintype.mem_piFinset.mpr; intro i
    rw [en]; exact choices_sub hm (Fintype.mem_piFinset.mp hz i)
  have size : (U.card:ℝ) = (n:ℝ)^7 := by
    unfold U V
    rw [Fintype.card_piFinset,Nat.cast_prod]
    simp [choices_card hm hn,Ix]
  have hp (l : ℕ) (hl : l.Prime) (h : l ∈ Ioc K F) : Sparse V (fun _ => (n:ℝ)) l := by
    have h1 : ¬(l:ℤ) ∣ m := fun hd => (mem_Ioc.mp h).1.not_ge
      (hl.dvd_factorial.mp (Int.natCast_dvd_natCast.mp hd))
    have h2 := mod_dvd hl (mem_Ioc.mp h).2
    rw [en] at h2
    have h3 : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    exact choices_sparse hm hn hl ((h3.dvd_or_dvd h2).resolve_left h1) h1
  have hq (z) (hz : z ∈ U) (l : ℕ) (hl : l.Prime) (h : l ≤ K) : ¬(l:ℤ) ∣ (encode z).frame.q := by
    intro he
    obtain ⟨i,hi⟩ := (prime_hits hl z).mp he
    obtain ⟨t,_,ht⟩ := mem_image.mp (Fintype.mem_piFinset.mp hz i)
    have h2 := dvd_mul_of_dvd_left (mod_dvd hl h) t
    change 1+m*t = z i at ht
    rw [← ht] at hi
    have hh : (l:ℤ) ∣ 1 := (dvd_add_left h2).mp hi
    exact hl.not_dvd_one (by exact_mod_cast hh)
  have he := density_loss (by omega : 0 < K) hD (W := fun _ => (n:ℝ))
    (fun _ => by positivity) hp hq
  change ∑ z ∈ U, (1-density F D z) ≤ _ at he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,size,prod_const,card_univ,
    Fintype.card_fin] at he
  have hk : (140:ℝ) ≤ K := by exact_mod_cast hK
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsmall : 70*(n:ℝ)^7*(K:ℝ)⁻¹ ≤ (n:ℝ)^7 / 2 := by
    have hk' : 0 < (K:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (n:ℝ)^7)]
  have hle := sum_le_sum_of_subset_of_nonneg hs (f := density F D) (fun z _ _ => (density_unit _ _
      z).1)
  have htotal : (n:ℝ)^7/2 ≤ ∑ z ∈ pool F, density F D z := by linarith
  unfold lower ave
  rw [en,Int.cast_mul]
  change 1 / (2*(m:ℝ)^7) ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ htotal
  exact le_of_eq (by field_simp)

open Classical in
private lemma periodic {F : ℕ} (hd : D ≤ F) {z t : Tup} (h : ∀ i, z i ≡ t i [ZMOD modulus F]) :
    density F D z = density F D t := by
  have h1 := (h 1).mul (h 4)
  have h2 := (h 2).mul (h 5)
  have h3 := (h 3).mul (h 6)
  have he : AllowedBase F (encode z) ↔ AllowedBase F (encode t) := by
    dsimp [AllowedBase,encode]
    rw [rel_congr (h 0) (((h 4).mul (h 5)).mul (h 6)),rel_congr h1 h2,rel_congr h1 h3,rel_congr h2
        h3]
  have hdv : modulus D ∣ modulus F := Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial hd)
  have hq : (encode z).frame.q ≡ (encode t).frame.q [ZMOD modulus D] :=
    Int.ModEq.of_dvd hdv ((h 0).mul ((h1.mul h2).mul h3))
  have hden : (encode z).frame.d ≡ (encode t).frame.d [ZMOD modulus D] :=
    Int.ModEq.of_dvd hdv (((h 0).pow 2).mul (((h 1).mul (h 2)).mul (h 3)))
  have ha : (encode z).frame.a ≡ (encode t).frame.a [ZMOD modulus D] :=
    Int.ModEq.of_dvd hdv ((h 1).mul ((h 4).pow 2))
  have hb : (encode z).frame.b ≡ (encode t).frame.b [ZMOD modulus D] :=
    Int.ModEq.of_dvd hdv ((h 2).mul ((h 5).pow 2))
  have hc : (encode z).frame.c ≡ (encode t).frame.c [ZMOD modulus D] :=
    Int.ModEq.of_dvd hdv ((h 3).mul ((h 6).pow 2))
  have ep : packets D (encode z).frame = packets D (encode t).frame := by
    apply filter_congr
    intro r _
    have hr := ((ha.mul_right r.1).add (hb.mul_right r.2.1)).add (hc.mul_right r.2.2)
    unfold allowed
    rw [rel_congr hden (Int.ModEq.refl _),rel_congr ha (Int.ModEq.refl _),
      rel_congr hb (Int.ModEq.refl _),rel_congr hc (Int.ModEq.refl _)]
    exact and_congr_left fun _ => ⟨fun e => hr.symm.trans (e.trans hq),
      fun e => hr.trans (e.trans hq.symm)⟩
  unfold density ratio; rw [he,ep]

noncomputable def upper (_w : ℕ) : RVec := fun i => if i = 6 then 1 else 2
noncomputable def bottom (w : ℕ) : RVec := fun i => if i = 6 then 1/2^w else 1

def domain (w : ℕ) : Set RVec := {y | ∀ i, bottom w i ≤ y i ∧ y i ≤ upper w i ∧ (i=6 → bottom w i <
    y i)}

noncomputable def densD (y : RVec) := y 0 ^ 2 * (y 1 * y 2 * y 3)
noncomputable def densW (y : RVec) := y 0 ^ 3 * y 1 ^ 2 * y 2 ^ 2 * y 3 ^ 2 * y 4 * y 5 * y 6
noncomputable def archFactor (y : RVec) := 3*densD y*vol (1/(3*densW y))
noncomputable def profile (w : ℕ) := (domain w).indicator archFactor
noncomputable def factor (w : ℕ) := ∫ y, profile w y

private lemma domain_meas (w : ℕ) : MeasurableSet (domain w) := by
  have e : domain w = Set.Icc (bottom w) (upper w) ∩ {y | bottom w 6 < y 6} := by
    ext y
    constructor
    · exact fun h => ⟨⟨fun i => (h i).1,fun i => (h i).2.1⟩,(h 6).2.2 rfl⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩ i
      exact ⟨h1 i,h2 i,by rintro rfl; exact h3⟩
  rw [e]
  exact measurableSet_Icc.inter (isOpen_lt continuous_const (continuous_apply _)).measurableSet

private lemma lower_pos_coord (w : ℕ) (i : Ix) : 0 < bottom w i := by
  unfold bottom;split <;> positivity

private lemma arch_at {y : RVec} (hy : ∀ i, 0 < y i) : ContinuousAt archFactor y := by
  have h0 : 0 < densW y := by
    unfold densW; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (hy 0) _)
      (pow_pos (hy 1) _)) (pow_pos (hy 2) _)) (pow_pos (hy 3) _)) (hy 4)) (hy 5)) (hy 6)
  have hd : Continuous densD := by unfold densD; fun_prop
  have hw : Continuous densW := by unfold densW; fun_prop
  exact (continuousAt_const.mul hd.continuousAt).mul (continuous_vol.continuousAt.comp
    (continuousAt_const.div (continuousAt_const.mul hw.continuousAt) (mul_pos
        (by norm_num) h0).ne'))

private lemma profile_integrable (w : ℕ) : Integrable (profile w) volume := by
  apply (integrable_indicator_iff (domain_meas w)).mpr
  have hc : ContinuousOn archFactor (Set.Icc (bottom w) (upper w)) := fun y hy =>
    (arch_at (fun i => (lower_pos_coord w i).trans_le (hy.1 i))).continuousWithinAt
  exact (hc.integrableOn_compact isCompact_Icc).mono_set fun _ h =>
    ⟨fun i => (h i).1,fun i => (h i).2.1⟩

private lemma profile_bound (w : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y, ‖profile w y‖ ≤ C := by
  have hc : ContinuousOn archFactor (Set.Icc (bottom w) (upper w)) := fun y hy =>
    (arch_at (fun i => (lower_pos_coord w i).trans_le (hy.1 i))).continuousWithinAt
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y
  by_cases hy : y ∈ domain w
  · unfold profile; rw [Set.indicator_of_mem hy]
    exact (hc y ⟨fun i => (hy i).1,fun i => (hy i).2.1⟩).trans (le_max_right _ _)
  · unfold profile; rw [Set.indicator_of_notMem hy,norm_zero]; exact zero_le_one.trans (le_max_left
      _ _)

private lemma profile_nonneg (w : ℕ) (y : RVec) : 0 ≤ profile w y := by
  by_cases hy : y ∈ domain w
  · have h (i) := (lower_pos_coord w i).trans_le (hy i).1
    unfold profile; rw [Set.indicator_of_mem hy]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (mul_pos (mul_pos (h 1) (h 2)) (h 3)).le)) measureReal_nonneg
  · unfold profile; rw [Set.indicator_of_notMem hy]

private lemma factor_pos {w : ℕ} (hw : 20 ≤ w) : 0 < factor w := by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (profile_nonneg w))
    (profile_integrable w)).mpr
  let A := Set.univ.pi (fun i => Set.Ioo (bottom w i) (upper w i)) ∩
    {y : RVec | 3*densW y < 1}
  have ho : IsOpen A := by
    apply IsOpen.inter
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    · apply isOpen_lt _ continuous_const; unfold densW; fun_prop
  have ha : A.Nonempty := by
    let a : RVec := fun i => if i=6 then 1/10000 else 3/2
    refine ⟨a,?_,?_⟩
    · intro i _; simp only [Set.mem_Ioo,bottom,upper,a]
      split
      · have h : (10000:ℝ) < 2^w := lt_of_lt_of_le (by norm_num : (10000:ℝ) < 2^20)
          (pow_le_pow_right₀ (by norm_num) hw)
        exact ⟨one_div_lt_one_div_of_lt (by norm_num) h,by norm_num⟩
      · norm_num
    · norm_num [a,densW]
  apply (ho.measure_pos volume ha).trans_le
  apply measure_mono
  rintro y ⟨hy,hz⟩
  have h (i) := hy i (Set.mem_univ i)
  have hp (i) := (lower_pos_coord w i).trans (h i).1
  have h1 : 0 < densW y := by
    unfold densW; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (hp 0) _)
      (pow_pos (hp 1) _)) (pow_pos (hp 2) _)) (pow_pos (hp 3) _)) (hp 4)) (hp 5)) (hp 6)
  have h2 : 0 < densD y := mul_pos (pow_pos (hp 0) _) (mul_pos (mul_pos (hp 1) (hp 2)) (hp 3))
  have hm : y ∈ domain w := fun i => ⟨(h i).1.le,(h i).2.le,fun _ => (h i).1⟩
  change profile w y ≠ 0
  unfold profile; rw [Set.indicator_of_mem hm]
  exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) h2)
    (vol_pos ((one_lt_div (by positivity : 0 < 3*densW y)).mpr hz))).ne'

private lemma profile_ae (w : ℕ) : ∀ᵐ y : RVec, ContinuousAt (profile w) y := by
  let I := Set.Icc (bottom w) (upper w)
  let J := Set.univ.pi fun i => Set.Ioo (bottom w i) (upper w i)
  have hj : IsOpen J := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hi : IsClosed I := isClosed_Icc
  have hae : J =ᵐ[volume] I := Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [hae] with y hy
  by_cases h : y ∈ I
  · have hm : y ∈ J := hy.mpr h
    have hsub : J ⊆ domain w := by
      intro z hz i
      have ht := hz i (Set.mem_univ i)
      exact ⟨ht.1.le,ht.2.le,fun _ => ht.1⟩
    apply (arch_at (y := y) fun i => (lower_pos_coord w i).trans_le (h.1 i)).congr
    filter_upwards [hj.mem_nhds hm] with z hz
    exact (Set.indicator_of_mem (hsub hz) archFactor).symm
  · have hsub : domain w ⊆ I := fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1⟩
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hi.isOpen_compl.mem_nhds h] with z hz
    exact (Set.indicator_of_notMem (fun h => hz (hsub h)) archFactor).symm

noncomputable def indices (t : RVec) := Fintype.piFinset fun i => Finset.Icc (1:ℤ) ⌊2*t i⌋
noncomputable def pt (t : RVec) (z : Tup) : RVec := fun i => z i / t i

def rep (F : ℕ) (z : Tup) : Tup := fun i => z i % modulus F

private lemma mem_pool {F : ℕ} {r : Tup} : r ∈ pool F ↔ ∀ i, 0 ≤ r i ∧ r i < modulus F := by
  simp [pool,Fintype.mem_piFinset,mods]

private lemma rep_mem (F : ℕ) (z : Tup) : rep F z ∈ pool F :=
  Fintype.mem_piFinset.mpr fun _ => mem_mods (mod_pos F) _

private lemma mem_indices {t : RVec} {z : Tup} : z ∈ indices t ↔ ∀ i, 0 < z i ∧ (z
    i:ℝ) ≤ 2*t i := by
  simp only [indices,Fintype.mem_piFinset,mem_Icc,Int.le_floor];rfl

private lemma domain_pos {w : ℕ} {y : RVec} (hy : y ∈ domain w) (i : Ix) : 0 < y i ∧ y i ≤ 2 := by
  refine ⟨(lower_pos_coord w i).trans_le (hy i).1,(hy i).2.1.trans ?_⟩
  unfold upper; split <;> norm_num

private lemma domain_indices {t : RVec} {w : ℕ} {z : Tup} (ht : ∀ i, 0 < t i)
    (hy : pt t z ∈ domain w) : z ∈ indices t := by
  apply mem_indices.mpr
  intro i
  have h := domain_pos hy i
  have hp : (0:ℝ) < z i := (div_pos_iff_of_pos_right (ht i)).mp h.1
  exact ⟨by exact_mod_cast hp,(div_le_iff₀ (ht i)).mp h.2⟩

noncomputable def sample (F : ℕ) (t : RVec) (r : Tup) (y : RVec) : Tup :=
  fun i => r i + modulus F * ⌊(y i*t i-r i)/modulus F⌋

noncomputable def pixel (F : ℕ) (t : RVec) (z : Tup) : Set RVec :=
  Set.univ.pi fun i => Set.Ico (pt t z i) (pt t z i + (modulus F:ℝ)/t i)

private lemma pixel_meas (F : ℕ) (t : RVec) (z : Tup) : MeasurableSet (pixel F t z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma pixel_sub (F : ℕ) (t : RVec) (z : Tup) :
    pixel F t z ⊆ Set.Icc (pt t z) (fun i => pt t z i + (modulus F:ℝ)/t i) :=
  fun _ h => ⟨fun i => (h i (Set.mem_univ i)).1,fun i => (h i (Set.mem_univ i)).2.le⟩

private lemma pixel_vol (F : ℕ) {t : RVec} (ht : ∀ i, 0 < t i) (z : Tup) :
    volume.real (pixel F t z) = (modulus F:ℝ)^7 / (∏ i, t i) := by
  have hm : 0 < (modulus F:ℝ) := by exact_mod_cast mod_pos F
  have he : pt t z ≤ fun i => pt t z i + (modulus F:ℝ)/t i :=
    fun i => le_add_of_nonneg_right (div_nonneg hm.le (ht i).le)
  rw [measureReal_def,pixel,Real.volume_pi_Ico_toReal he]
  simp [prod_div_distrib,Ix]

variable {t : RVec} {F : ℕ} {r z : Tup} {y : RVec}

private lemma sample_spec (F : ℕ) (ht : ∀ i, 0 < t i) (r : Tup) (y : RVec) :
    y ∈ pixel F t (sample F t r y) := by
  have hm : (0:ℝ) < modulus F := by exact_mod_cast mod_pos F
  intro i _
  let a := (y i*t i-r i)/modulus F
  have h1 := (le_div_iff₀ hm).mp (Int.floor_le a)
  have h2 := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one a)
  change ((r i+modulus F*⌊a⌋:ℤ):ℝ)/t i ≤ y i ∧
    y i < ((r i+modulus F*⌊a⌋:ℤ):ℝ)/t i + (modulus F:ℝ)/t i
  rw [div_le_iff₀ (ht i),← add_div,lt_div_iff₀ (ht i)]
  push_cast; constructor <;> linarith

private lemma sample_res (hr : r ∈ pool F) (t y : RVec) : rep F (sample F t r y) = r := by
  funext i
  have h := mem_pool.mp hr i
  simp [rep,sample,Int.emod_eq_of_lt h.1 h.2]

private lemma sample_unique (ht : ∀ i, 0 < t i) (hr : r ∈ pool F) (hz : rep F z = r)
    (hy : y ∈ pixel F t z) : sample F t r y = z := by
  have he := (sample_res hr t y).trans hz.symm
  have hh := sample_spec F ht r y
  funext i
  have hd : modulus F ∣ z i - sample F t r y i := Int.modEq_iff_dvd.mp (congrFun he i)
  obtain ⟨k,hk⟩ := hd
  have h' : (z i:ℝ) - sample F t r y i = (modulus F:ℝ)*k := by exact_mod_cast hk
  have h1 := hy i (Set.mem_univ i)
  have h2 := hh i (Set.mem_univ i)
  simp only [Set.mem_Ico,pt,← add_div,div_le_iff₀ (ht i),lt_div_iff₀ (ht i)] at h1 h2
  have hm : 0 < (modulus F:ℝ) := by exact_mod_cast mod_pos F
  have hv : (-1:ℝ) < k ∧ (k:ℝ) < 1 := by
    constructor <;> apply lt_of_mul_lt_mul_left _ hm.le <;> linarith
  have hv' : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast hv
  rw [show k = 0 by omega,mul_zero] at hk
  exact (sub_eq_zero.mp hk).symm

noncomputable def gridSum (F w : ℕ) (t : RVec) (r : Tup) :=
  ∑ z ∈ indices t with rep F z = r, profile w (pt t z)

noncomputable def pixels (F w : ℕ) (t : RVec) (r : Tup) (y : RVec) :=
  ∑ z ∈ indices t with rep F z = r, (pixel F t z).indicator (fun _ => profile w (pt t z)) y

private lemma pixels_eq (w : ℕ) (ht : ∀ i, 0 < t i) (hr : r ∈ pool F) (y : RVec) :
    pixels F w t r y = profile w (pt t (sample F t r y)) := by
  let z := sample F t r y
  have hz : rep F z = r := sample_res hr t y
  unfold pixels
  by_cases h : z ∈ indices t
  · rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨h,hz⟩),Set.indicator_of_mem (sample_spec F ht r y)]
    intro u hu hn
    exact Set.indicator_of_notMem (fun he => hn (sample_unique ht hr (mem_filter.mp hu).2
        he).symm) _
  · rw [sum_eq_zero]
    · exact (Set.indicator_of_notMem (fun he => h (domain_indices ht he)) archFactor).symm
    intro u hu
    obtain ⟨hu,hf⟩ := mem_filter.mp hu
    apply Set.indicator_of_notMem
    intro he
    apply h
    unfold z; rw [sample_unique ht hr hf he]; exact hu

private lemma pixels_integral (w : ℕ) (ht : ∀ i, 0 < t i) (r : Tup) (F : ℕ) :
    (∫ y, pixels F w t r y) = (modulus F:ℝ)^7 / (∏ i, t i) * gridSum F w t r := by
  unfold pixels gridSum
  rw [integral_finsetSum,mul_sum]
  · apply sum_congr rfl
    intro z _
    rw [integral_indicator_const _ (pixel_meas _ _ _),pixel_vol F ht z,smul_eq_mul]
  · intro z _
    apply (integrable_indicator_iff (pixel_meas F t z)).mpr
    exact integrableOn_const (measure_lt_top_mono (pixel_sub _ _ _) isCompact_Icc.measure_lt_top).ne

variable {T : ℝ → RVec}

private lemma grid_limit (w : ℕ) (hr : r ∈ pool F)
    (ht : ∀ i, Tendsto (fun B => T B i) atTop atTop) :
    Tendsto (fun B => gridSum F w (T B) r / (∏ i, T B i)) atTop
      (nhds (factor w / (modulus F:ℝ)^7)) := by
  have hm : 0 < (modulus F:ℝ) := by exact_mod_cast mod_pos F
  have hpos : ∀ᶠ B in atTop, ∀ i, 0 < T B i := eventually_all.mpr
    fun i => (ht i).eventually (eventually_gt_atTop 0)
  have hone : ∀ᶠ B in atTop, ∀ i, (modulus F:ℝ) ≤ T B i := eventually_all.mpr
    fun i => (ht i).eventually (eventually_ge_atTop _)
  have hsm (y : RVec) : Tendsto (fun B => pt (T B) (sample F (T B) r y)) atTop (nhds y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hd := (ht i).inv_tendsto_atTop.const_mul (modulus F:ℝ)
    rw [mul_zero] at hd
    have he := tendsto_const_nhds.sub (a := y i) hd
    rw [sub_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with B hb
      have h := (sample_spec F hb r y i (Set.mem_univ i)).2
      change y i - (modulus F:ℝ)*(T B i)⁻¹ ≤ _
      rw [← div_eq_mul_inv]; exact (sub_lt_iff_lt_add.mpr h).le
    · filter_upwards [hpos] with B hb
      exact (sample_spec F hb r y i (Set.mem_univ i)).1
  obtain ⟨C,hC,hb⟩ := profile_bound w
  let K : Set RVec := Set.Icc 0 (fun _ => 3)
  have hI : Integrable (K.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const
        isCompact_Icc.measure_lt_top.ne)
  let f := fun B y => pixels F w (T B) r y
  have hM : ∀ᶠ B in atTop, AEStronglyMeasurable (f B) volume := by
    apply Eventually.of_forall; intro B
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i _; exact measurable_const.indicator (pixel_meas _ _ _)
  have hdom : ∀ᶠ B in atTop, ∀ᵐ y, ‖f B y‖ ≤ K.indicator (fun _ => C) y := by
    filter_upwards [hpos,hone] with B h1 h2
    apply Eventually.of_forall
    intro y
    dsimp [f]; rw [pixels_eq w h1 hr]
    by_cases h : y ∈ K
    · rw [Set.indicator_of_mem h]; exact hb _
    · rw [Set.indicator_of_notMem h]
      have hn : pt (T B) (sample F (T B) r y) ∉ domain w := by
        intro hx
        apply h
        have h3 (i) := sample_spec F h1 r y i (Set.mem_univ i)
        refine ⟨fun i => (domain_pos hx i).1.le.trans (h3 i).1,?_⟩
        intro i; change y i ≤ 3
        have he := (div_le_one (h1 i)).mpr (h2 i)
        linarith [(h3 i).2,(domain_pos hx i).2]
      simp [profile,hn]
  have hlim : ∀ᵐ y, Tendsto (fun B => f B y) atTop (nhds (profile w y)) := by
    filter_upwards [profile_ae w] with y hy
    apply (hy.tendsto.comp (hsm y)).congr'
    filter_upwards [hpos] with B h1
    exact (pixels_eq w h1 hr y).symm
  have ht' := tendsto_integral_filter_of_dominated_convergence _ hM hdom hI hlim
  apply (ht'.div_const ((modulus F:ℝ)^7)).congr'
  filter_upwards [hpos] with B h1
  dsimp only [f]
  rw [pixels_integral w h1]
  have h2 : 0 < ∏ i, T B i := prod_pos fun i _ => h1 i
  field_simp

noncomputable def smoothSum (F D w : ℕ) (t : RVec) :=
  (∑ z ∈ indices t, density F D z * profile w (pt t z)) / (∏ i, t i)

private lemma smooth_limit (w : ℕ) (hd : D ≤ F) (ht : ∀ i, Tendsto (fun B => T B i) atTop atTop) :
    Tendsto (fun B => smoothSum F D w (T B)) atTop (nhds (ave F D * factor w)) := by
  have he (t : RVec) : smoothSum F D w t =
      ∑ r ∈ pool F, density F D r * (gridSum F w t r / (∏ i, t i)) := by
    unfold smoothSum gridSum
    rw [← sum_fiberwise_of_maps_to (s := indices t) (g := rep F) (fun z _ => rep_mem F z),sum_div]
    apply sum_congr rfl;intro r _
    rw [← mul_div_assoc,mul_sum]
    apply congrArg (· / ∏ i, t i)
    apply sum_congr rfl; intro z hz
    rw [← (mem_filter.mp hz).2, periodic (z := rep F z) (t := z) hd (fun _ => reduce _ _)]
  have hv : ave F D * factor w = ∑ r ∈ pool F, density F D r * (factor w / (modulus F:ℝ)^7) := by
    rw [← sum_mul,ave]; ring
  simp_rw [he,hv]
  exact tendsto_finsetSum _ (fun r hr => (grid_limit w hr ht).const_mul _)

open Classical in
noncomputable def trueDensity (D : ℕ) (z : Tup) :=
  if Good (encode z) then ratio D (encode z).frame else 0

noncomputable def trueSum (D w : ℕ) (t : RVec) :=
  (∑ z ∈ indices t, trueDensity D z * profile w (pt t z)) / (∏ i, t i)

noncomputable def ints (t : RVec) (i : Ix) := Icc (1:ℤ) ⌊2*t i⌋

private lemma indices_sparse (ht : ∀ i, 0 < t i) (l : ℕ) (hl : l.Prime) :
    Sparse (ints t) (fun i => 4*t i) l := by
  have hsub (i) : ints t i ⊆ window (2*t i) := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hv
    have h3 : 0 < v := h1
    exact mem_window.mpr ⟨h3.ne', by
      rw [abs_of_pos (by positivity : 0 < (v:ℝ))]; exact Int.le_floor.mp h2⟩
  refine ⟨fun i => mul_nonneg (by norm_num) (ht i).le,?_,?_⟩
  · intro i
    have hh := ht i
    exact (Nat.cast_le.mpr (card_le_card (hsub i))).trans ((window_card
        (by positivity)).trans_eq (by ring))
  · intro i
    have hi := ht i
    have hl' := hl.pos
    have h := window_multiples (show 0 ≤ 2*t i by positivity) (show 0 < (l:ℤ) by positivity)
    rw [Int.cast_natCast] at h
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply le_trans _ (h.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hsub
        i))))
      (by positivity)

open Classical in
private lemma approx {w : ℕ} {K : ℝ} (hk : 0 < K) (h : ∀ y, ‖profile w y‖ ≤ K)
    (ht : ∀ i, 0 < t i) (hF : 0 < F) (D : ℕ) :
    |trueSum D w t - smoothSum F D w t| ≤ 49*4^7*K/F := by
  let S := collisions (ints t) F
  have hp : 0 < ∏ i, t i := prod_pos fun i _ => ht i
  have hcard : (S.card:ℝ) ≤ 49*(4^7 * ∏ i, t i)*(F:ℝ)⁻¹ := by
    have he := collisions_cost hF (W := fun i => 4*t i) (fun i => mul_nonneg
        (by norm_num) (ht i).le)
      (V := ints t) (fun l hl _ => indices_sparse ht l hl)
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Ix] using he
  have hs : S ⊆ indices t := filter_subset _ _
  unfold trueSum smoothSum
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z ∈ indices t, if z ∈ S then K else 0 := by
      apply sum_le_sum
      intro z hz
      by_cases g : Good (encode z)
      · simp only [trueDensity,density,g,allow_good F g,ite_true,sub_self,abs_zero]
        split <;> positivity
      · rw [trueDensity,ite_eq_right g,zero_mul,zero_sub,abs_neg]
        by_cases he : AllowedBase F (encode z)
        · have hc : z ∈ S := mem_filter.mpr ⟨hz,collide_large (fun i => (mem_indices.mp hz i).1) he
            g⟩
          rw [ite_eq_left hc,abs_mul,abs_of_nonneg (density_unit F D z).1]
          apply le_trans (mul_le_mul_of_nonneg_right (density_unit F D z).2 (abs_nonneg _))
          rw [one_mul,← Real.norm_eq_abs]; exact h _
        · rw [density,ite_eq_right he,zero_mul,abs_zero]; split <;> positivity
    _ = S.card * K := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hcard hk.le).trans
      exact le_of_eq (by ring)

private lemma true_limit (w : ℕ) (hw : 20 ≤ w) (D : ℕ) : ∃ c : ℝ, lower 140 * factor w ≤ c ∧
    ∀ T : ℝ → RVec, (∀ i, Tendsto (fun B => T B i) atTop atTop) →
      Tendsto (fun B => trueSum D w (T B)) atTop (nhds c) := by
  obtain ⟨K,hK,hb⟩ := profile_bound w
  let l := lower 140 * factor w
  let f := fun F => ave F D * factor w
  have h0 : Tendsto (fun F : ℕ => 49*4^7*K/(F:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (49*4^7*K)
  have closeness (T : ℝ → RVec) (ht : ∀ i, Tendsto (fun B => T B i) atTop atTop)
      (ε : ℝ) (he : 0 < ε) : ∀ᶠ F in atTop, ∀ᶠ B in atTop, |trueSum D w (T B)-f F| < ε := by
    have ht' : ∀ᶠ B in atTop, ∀ i, 0 < T B i := eventually_all.mpr fun i =>
      (ht i).eventually (eventually_gt_atTop 0)
    filter_upwards [eventually_ge_atTop D,eventually_gt_atTop 0,h0.eventually (gt_mem_nhds (half_pos
        he))]
      with F hD hF hε
    filter_upwards [ht',Metric.tendsto_nhds.mp (smooth_limit w hD ht) _ (half_pos he)] with B htB h'
    rw [Real.dist_eq] at h'
    apply (abs_sub_le _ (smoothSum F D w (T B)) _).trans_lt
    unfold f; linarith [approx hK hb htB hF D]
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (closeness (fun B _ => B) (fun _ => tendsto_id) _ (half_pos
        he))
    refine ⟨N,?_⟩
    intro i hi j hj
    obtain ⟨B,h₁,h₂⟩ := ((hN i hi).and (hN j hj)).exists
    rw [Real.dist_eq]
    apply (abs_sub_le (f i) (trueSum D w (fun _ => B)) (f j)).trans_lt
    rw [abs_sub_comm (f i)]; linarith
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c,ge_of_tendsto hc ?_,?_⟩
  · filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 140] with F hd hf
    exact mul_le_mul_of_nonneg_right (ave_lower le_rfl hf hd) (factor_pos hw).le
  · intro T ht
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨F,hf,hc'⟩ := ((closeness T ht _ (half_pos he)).and
      (Metric.tendsto_nhds.mp hc _ (half_pos he))).exists
    rw [Real.dist_eq] at hc'
    filter_upwards [hf] with B hb
    rw [Real.dist_eq]
    exact (abs_sub_le _ (f F) _).trans_lt (by linarith)

noncomputable def radii (x : Space) (B : ℝ) : RVec :=
  ![rate B (x 0),rate B (x 1),rate B (x 2),rate B (x 3),rate B (x 4),rate B (x 5),free B x]

private lemma free_pos (x : Space) (h : 0 < B) : 0 < free B x := by
  unfold free baseWeight rate; positivity

private lemma radii_pos (x : Space) (h : 0 < B) (i : Ix) : 0 < radii x B i := by
  have hf := free_pos x h
  fin_cases i <;> simp [radii] <;> first | exact hf | apply rate_pos

private lemma radii_top (hx : x ∈ chamber) (i : Ix) : Tendsto (fun B => radii x B
    i) atTop atTop := by
  have ht (j : Fin 6) : Tendsto (fun B => rate B (x j)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop (hx.1 j))).atTop_div_const
      (by norm_num : (0:ℝ)<2)
  have hu : Tendsto (fun B => free B x) atTop atTop := by
    have hlin : Tendsto (fun B : ℝ => Real.log 3 + 11*Real.log 2 + lastExp x * Real.log B)
        atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop hx.2.1).eventually
        (eventually_ge_atTop (b - (Real.log 3 + 11*Real.log 2)))] with B hB
      linarith
    have hv := Real.tendsto_exp_atTop.comp hlin
    apply hv.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with B hb
    dsimp only [Function.comp_apply]
    rw [← log_free hb,Real.exp_log (free_pos x (zero_lt_one.trans hb))]
  fin_cases i
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact hu

private lemma radii_weight (x : Space) (B : ℝ) : densW (radii x B) = 3*B := by
  let W := baseWeight (rate B (x 0)) (rate B (x 1)) (rate B (x 2)) (rate B (x 3))
    (rate B (x 4)) (rate B (x 5))
  have h : 0 < W := by unfold W baseWeight rate; positivity
  exact mul_div_cancel₀ _ h.ne'

private lemma product_weight (t : RVec) : (∏ i, t i) * densD t = densW t := by
  simp [Ix,Fin.prod_univ_succ,densD,densW]; ring

private lemma norm_d (t : RVec) (z : Tup) :
    densD (pt t z) = ((encode z).frame.d:ℝ) / densD t := by
  dsimp [densD,pt,encode,Spine.frame]; push_cast; simp only [div_eq_mul_inv,mul_inv_rev];ring

private lemma norm_w (t : RVec) (z : Tup) :
    densW (pt t z) = ((encode z).weight:ℝ) / densW t := by
  rw [Spine.weight_eq]
  dsimp [densW,pt,encode]; push_cast; simp only [div_eq_mul_inv,mul_inv_rev];ring

private lemma arch_formula (x : Space) (h : 0 < B) (z : Tup) :
    archFactor (pt (radii x B) z) / (∏ i, radii x B i) =
    (encode z).frame.d * vol (level B (encode z).frame) / B := by
  have hb := radii_weight x B
  rw [archFactor,norm_w,norm_d,hb,show 3*(((encode z).weight:ℝ)/(3*B)) =
    ((encode z).weight:ℝ)/B by field_simp]
  rw [one_div,inv_div,Spine.weight,Int.cast_mul]
  unfold level
  rw [← product_weight] at hb
  have eq : B = (∏ i, radii x B i)*densD (radii x B)/3 := by linarith
  conv_rhs => arg 2; rw [eq]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

private lemma arch_vanish (g : Good s) (hw : 3 * B < s.weight) :
    vol (level B s.frame) = 0 := by
  have hd := g.valid.hd
  have hq := g.valid.hq
  have hh : 3 * level B s.frame < 1 := by
    unfold level
    rw [← mul_div_assoc,div_lt_one (by positivity),← Int.cast_mul]
    exact hw
  have he : {v : Plane | arch (level B s.frame) v} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
    intro hv
    linarith [(le_abs_self _).trans hv.2.1,(le_abs_self _).trans hv.2.2.1,
      (le_abs_self _).trans hv.2.2.2.1]
  rw [vol,he,measureReal_empty]

private lemma model_domain {w : ℕ} (hb : 1 < B) (x : Space) (z : Tup) :
    encode z ∈ bulkSet w B x ↔ Good (encode z) ∧ ((encode z).weight:ℝ) ≤ 3*B ∧
      pt (radii x B) z ∈ domain w := by
  have h0 := zero_lt_one.trans hb
  have ht := radii_pos x h0
  have u := free_pos x h0
  have aux {i : Ix} (hi : i ≠ 6) :
      (bottom w i ≤ pt (radii x B) z i ∧ pt (radii x B) z i ≤ upper w i ∧
        (i=6 → bottom w i < pt (radii x B) z i)) ↔ z i ∈ seg (radii x B i) := by
    simp [bottom,upper,pt,hi,one_le_div (ht i),div_le_iff₀ (ht i),mem_seg]
  have last : (bottom w 6 ≤ pt (radii x B) z 6 ∧ pt (radii x B) z 6 ≤ upper w 6 ∧
        ((6:Ix)=6 → bottom w 6 < pt (radii x B) z 6)) ↔
        free B x/2^w < (z 6:ℝ) ∧ (z 6:ℝ) ≤ free B x := by
    change 1/(2:ℝ)^w ≤ (z 6:ℝ)/free B x ∧ (z 6:ℝ)/free B x ≤ 1 ∧
      ((6:Ix)=6 → 1/(2:ℝ)^w < (z 6:ℝ)/free B x) ↔ _
    rw [le_div_iff₀ u,div_le_iff₀ u,lt_div_iff₀ u,one_mul,div_mul_eq_mul_div,one_mul]
    exact ⟨fun h => ⟨h.2.2 rfl,h.2.1⟩,fun h => ⟨h.1.le,h.2,fun _ => h.1⟩⟩
  constructor
  · intro hs
    obtain ⟨hc,hn⟩ := mem_filter.mp hs
    have he := cluster_free hb hc
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ((in_cluster hb).mp hc).2
    obtain ⟨g,hw⟩ := mem_bases.mp ((in_cluster hb).mp hc).1
    refine ⟨g,hw,?_⟩
    intro i; fin_cases i
    · exact (aux (by decide : (0:Ix) ≠ 6)).mpr h1
    · exact (aux (by decide : (1:Ix) ≠ 6)).mpr h2
    · exact (aux (by decide : (2:Ix) ≠ 6)).mpr h3
    · exact (aux (by decide : (3:Ix) ≠ 6)).mpr h4
    · exact (aux (by decide : (4:Ix) ≠ 6)).mpr h5
    · exact (aux (by decide : (5:Ix) ≠ 6)).mpr h6
    · exact last.mpr ⟨hn,he⟩
  · rintro ⟨g,hw,hy⟩
    have he (i : Ix) (hi : i ≠ 6) := (aux hi).mp (hy i)
    exact mem_filter.mpr ⟨(in_cluster hb).mpr ⟨mem_bases.mpr ⟨g,hw⟩,
      ⟨he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide),he 4 (by decide),
        he 5 (by decide)⟩⟩,
      (last.mp (hy 6)).1⟩

open Classical in
private lemma model_eq {w : ℕ} (hb : 1 < B) (x : Space) (D : ℕ) :
    modelCount w D B x = trueSum D w (radii x B) := by
  let t := radii x B
  let I := (indices t).filter fun z => encode z ∈ bulkSet w B x
  have he : bulkSet w B x = I.image encode := by
    ext s; constructor
    · intro hs
      have h : encode (decode s) ∈ bulkSet w B x := hs
      exact mem_image.mpr ⟨decode s,mem_filter.mpr ⟨domain_indices (radii_pos x (zero_lt_one.trans
          hb))
        ((model_domain hb x _).mp h).2.2,h⟩,rfl⟩
    · intro hs; obtain ⟨z,h,rfl⟩ := mem_image.mp hs; exact (mem_filter.mp h).2
  unfold modelCount trueSum
  rw [he,sum_image encode_inj.injOn,sum_div,sum_div]
  apply Eq.trans _ (sum_subset (show I ⊆ indices t from filter_subset _ _) ?_)
  · apply sum_congr rfl
    intro z hz
    obtain ⟨g,_,h⟩ := (model_domain hb x z).mp (mem_filter.mp hz).2
    rw [trueDensity,ite_eq_left g,profile,Set.indicator_of_mem h,mul_div_assoc,arch_formula x
        (zero_lt_one.trans hb)]
    unfold predicted; ring
  · intro z hz hn
    have h : encode z ∉ bulkSet w B x := fun h => hn (mem_filter.mpr ⟨hz,h⟩)
    by_cases g : Good (encode z)
    · by_cases ha : pt (radii x B) z ∈ domain w
      · have hw : 3*B < (encode z).weight := lt_of_not_ge fun hw => h ((model_domain hb x z).mpr
          ⟨g,hw,ha⟩)
        rw [profile,Set.indicator_of_mem ha,mul_div_assoc,arch_formula x (zero_lt_one.trans
            hb),arch_vanish g hw]
        ring
      · simp [profile,ha]
    · simp [trueDensity,g]

end Density

open Density in
private theorem model_limit (w : ℕ) (hw : 20 ≤ w) : ∃ l : ℝ, 0 < l ∧ ∀ D : ℕ, 0 < D →
    ∃ c : ℝ, l ≤ c ∧ ∀ x ∈ chamber, Tendsto (fun B => modelCount w D B x) atTop (nhds c) := by
  refine ⟨lower 140 * factor w,mul_pos (lower_pos _) (factor_pos hw),?_⟩
  intro D _
  obtain ⟨c,hc,hlim⟩ := true_limit w hw D
  refine ⟨c,hc,?_⟩
  intro x hx
  apply (hlim (radii x) (radii_top hx)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hb
  exact (model_eq hb x D).symm

end Sieve

open Sieve in
theorem bulk_limit (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ chamber,
    Tendsto (fun B => bulk (n+20) B x) atTop (nhds c) := by
  let w := n+20
  obtain ⟨l,hl,h⟩ := model_limit w (by omega)
  suffices H : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, l ≤ c ∧ ∀ x ∈ chamber,
      ∀ᶠ B in atTop, |bulk w B x - c| < ε by
    obtain ⟨c,hle,hc⟩ := approximation_limit (F := fun x B => bulk w B x) H
    exact ⟨c,hl.trans_le hle,hc⟩
  intro ε he
  have ht : Tendsto (fun D : ℕ => 288*(w:ℝ)*(49545216*((2:ℝ)^w)^2/D)) atTop (nhds 0) := by
    simpa only [mul_zero,div_eq_mul_inv,Pi.inv_apply] using!
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul
        (49545216*((2:ℝ)^w)^2)).const_mul (288*(w:ℝ))
  have he' : 0 < ε/3 := by positivity
  obtain ⟨D,hd,heD⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds he'))).exists
  obtain ⟨c,hc,hlim⟩ := h D hd
  refine ⟨c,hc,?_⟩
  intro x hx
  filter_upwards [compare_bulk hx w hd _ he', Metric.tendsto_nhds.mp (hlim x hx) _ he'] with B h1 h2
  rw [Real.dist_eq] at h2
  exact (abs_sub_le (bulk w B x) (modelCount w D B x) c).trans_lt (by linarith)

end Smooth
end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
