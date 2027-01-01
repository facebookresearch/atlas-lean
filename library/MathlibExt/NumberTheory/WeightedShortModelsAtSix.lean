/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace WeightedSix
noncomputable section
private def shield {α : Type*} (v : α) : α := Classical.choose (show ∃ w,w=v from ⟨v,rfl⟩)
private lemma unshield {α : Type*} (v : α) : shield v=v := Classical.choose_spec (show ∃ w,
    w=v from ⟨v,rfl⟩)
/-- The coefficient box, omitting the zero pair. -/
public def rect (x y : ℤ) : Finset (ℤ×ℤ) := shield (((Finset.Icc (-x) x) ×ˢ (Finset.Icc
    (-y) y)).erase (0,0))
private def box := rect 1296 46656
private def scale (d : ℕ) (v : ℤ × ℤ) : ℤ×ℤ := ((d:ℤ) ^ 4 * v.1, (d:ℤ) ^ 6 * v.2)
private def smallBox (d : ℕ) := rect (1296/(d:ℤ)^4) (46656/(d:ℤ)^6)
private def mults (d : ℕ) := (smallBox d).image (scale d)
private abbrev divides (d : ℕ) (v : ℤ × ℤ) := (d:ℤ) ^ 4 ∣ v.1 ∧ (d:ℤ) ^ 6 ∣ v.2
/-- Normalization among short equations by integral scalings of weights four and six. -/
public def normal (v : ℤ × ℤ) := ∀ d : ℕ, d.Prime → ¬divides d v
private lemma mem (x y : ℤ) (v : ℤ × ℤ) : v ∈ rect x y ↔ v ≠ 0 ∧ |v.1| ≤ x ∧ |v.2| ≤ y := by
  change _ ↔ v≠(0,0) ∧ _
  simp [rect,unshield,abs_le]
private lemma cardRect (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (rect x y).card=(2*x+1).toNat*(2*y+1).toNat-1 := by
  have A : (0:ℤ)∈Finset.Icc (-x) x := Finset.mem_Icc.mpr ⟨by omega,hx⟩
  have B : (0:ℤ)∈Finset.Icc (-y) y := Finset.mem_Icc.mpr ⟨by omega,hy⟩
  unfold rect; rw [unshield,Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨A,B⟩)]
  change ((Finset.Icc (-x) x) ×ˢ (Finset.Icc (-y) y)).card-1=_
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc]; congr 2 <;> omega
private lemma memM {d : ℕ} (hd : 0 < d) (v : ℤ × ℤ) : v ∈ mults d ↔ v ∈ box ∧ divides d v := by
  have hp (n : ℕ) : 0<(d:ℤ)^n := by positivity
  have test (t B : ℤ) (n : ℕ) : |(d:ℤ)^n*t|≤B ↔ |t|≤B/(d:ℤ)^n := by
    rw [abs_mul,abs_of_pos (hp n),mul_comm,Int.le_ediv_iff_mul_le (hp n)]
  rw [mults,Finset.mem_image]; constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩; rw [smallBox,mem] at h; rw [box,mem]
    refine ⟨⟨?_,(test ..).mpr h.2.1,(test ..).mpr h.2.2⟩,⟨a,rfl⟩,⟨b,rfl⟩⟩
    intro z; apply h.1; have l := congrArg Prod.fst z; have r := congrArg Prod.snd z
    exact Prod.ext ((mul_eq_zero.mp l).resolve_left (hp 4).ne') ((mul_eq_zero.mp
      r).resolve_left (hp 6).ne')
  · rintro ⟨h,⟨a,ha⟩,⟨b,hb⟩⟩; have e : v=scale d (a,b) := Prod.ext ha hb; rw [e] at h ⊢
    rw [box,mem] at h; refine ⟨(a,b),?_,rfl⟩; rw [smallBox,mem]
    refine ⟨?_,(test ..).mp h.2.1,(test ..).mp h.2.2⟩
    intro z; apply h.1; have l := congrArg Prod.fst z; have r := congrArg Prod.snd z
    change a=0 at l; change b=0 at r; rw [l,r]; simp [scale]
private lemma mc {d : ℕ} (hd : 0 < d) : (mults d).card = (smallBox d).card := by
  apply Finset.card_image_of_injective; intro a b h
  have l := congrArg Prod.fst h; have r := congrArg Prod.snd h
  exact Prod.ext (mul_left_cancel₀ (by positivity : (d:ℤ)^4≠0) l) (mul_left_cancel₀
    (by positivity : (d:ℤ)^6≠0) r)
private lemma leSix {d : ℕ} {v : ℤ × ℤ} (hv : v ∈ box) (h : divides d v) : d ≤ 6 := by
  rw [box,mem] at hv; by_contra! big
  have a : (1296:ℤ)<(d:ℤ)^4 := by exact_mod_cast (Nat.pow_lt_pow_left big (by decide : 4≠0))
  have b : (46656:ℤ)<(d:ℤ)^6 := by exact_mod_cast (Nat.pow_lt_pow_left big (by decide : 6≠0))
  have z (n : ℤ) (c : ℤ) (hn : c ∣ n) (lt : |n|<c) : n=0 := by
    by_contra ne
    have hh : c ∣ |n| := by
      rcases abs_choice n with e|e <;> rw [e]
      · exact hn
      · exact dvd_neg.mpr hn
    exact (not_le.mpr lt) (Int.le_of_dvd (abs_pos.mpr ne) hh)
  exact hv.1 (Prod.ext (z _ _ h.1 (hv.2.1.trans_lt a)) (z _ _ h.2 (hv.2.2.trans_lt b)))
private def bad := mults 2 ∪ mults 3 ∪ mults 5
private lemma keep (v : ℤ × ℤ) : v ∈ box \ bad ↔ v ∈ box ∧ normal v := by
  simp only [Finset.mem_sdiff,bad,Finset.mem_union,memM (by decide : 0<2),memM
    (by decide : 0<3),memM (by decide : 0<5)]
  constructor
  · rintro ⟨hv,h⟩; refine ⟨hv,fun d hd hm => ?_⟩; have l := leSix hv hm
    have e : d=2 ∨ d=3 ∨ d=5 := by
      interval_cases d <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime _) hd)
    rcases e with rfl|rfl|rfl <;> tauto
  · rintro ⟨hv,h⟩; have a := h 2 (by decide); have b := h 3 (by decide); have c := h 5 (by decide)
    tauto
private lemma cop {d e : ℕ} (h : d.Coprime e) (v : ℤ × ℤ) : divides (d * e) v ↔ divides d v ∧
    divides e v := by
  have f (n : ℕ) (x : ℤ) : (((d*e:ℕ):ℤ)^n ∣ x) ↔ (d:ℤ)^n∣x ∧ (e:ℤ)^n∣x := by
    rw [Nat.cast_mul,mul_pow]; constructor
    · intro z; exact ⟨(dvd_mul_right ..).trans z,(dvd_mul_left ..).trans z⟩
    · rintro ⟨a,b⟩; exact ((Nat.isCoprime_iff_coprime.mpr h).pow_left.pow_right).mul_dvd a b
  unfold divides; rw [f,f]; tauto
private lemma inter {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hp : d.Coprime e) : mults d ∩ mults
    e=mults (d*e) := by
  ext v; rw [Finset.mem_inter,memM hd,memM he,memM (Nat.mul_pos hd he),cop hp]; tauto
private lemma count : (box \ bad).card=241718520 := by
  have c (d : ℕ) (hd : 0<d) :
    (mults d).card=(2*(1296/(d:ℤ)^4)+1).toNat*(2*(46656/(d:ℤ)^6)+1).toNat-1 := by
    rw [mc hd,smallBox,cardRect] <;> positivity
  have sub : bad ⊆ box := by
    intro v; simp only [bad,Finset.mem_union,memM (by decide : 0<2),memM (by decide : 0<3),
      memM (by decide : 0<5)]; tauto
  have nil (d : ℕ) (hd : 6<d) : mults d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro v hv; rw [memM (by omega)] at hv
    have := leSix hv.1 hv.2; omega
  rw [Finset.card_sdiff_of_subset sub,box,cardRect _ _ (by decide) (by decide),bad,
    Finset.card_union,Finset.union_inter_distrib_right,inter (by decide : 0<2)
      (by decide : 0<5) (by decide),inter (by decide : 0<3) (by decide : 0<5) (by decide),
        nil 10 (by decide),nil 15 (by decide)]
  rw [Finset.card_union,inter (by decide : 0<2) (by decide : 0<3) (by decide)]
  simp only [Finset.empty_union,Finset.card_empty,Nat.sub_zero]
  rw [c 2 (by decide),c 3 (by decide),c 5 (by decide),c 6 (by decide)]; decide +kernel
/-- The integral singular pairs (−3t²,2t³), by the parameter of the cuspidal discriminant locus.
The nonzero pairs in the box |a| ≤ 1296, |b| ≤ 46656 correspond to 1 ≤ |t| ≤ 20. -/
public def cusp (t : ℤ) : ℤ×ℤ := (-3*t^2,2*t^3)
private lemma param (v : ℤ × ℤ) (hz : 4 * v.1 ^ 3 + 27 * v.2 ^ 2 = 0)
    (nv : v ≠ 0) : ∃ t, v = cusp t := by
  obtain ⟨x,y⟩ := v; dsimp only at hz; have nx : x≠0 := by
    intro h; subst x; have : y=0 := by nlinarith [sq_nonneg y]
    exact nv (by rw [this]; rfl)
  have h : (4:ℚ)*x^3+27*y^2=0 := by exact_mod_cast hz
  have nx' : (x:ℚ)≠0 := by exact_mod_cast nx
  let t : ℚ := -3*y/(2*x); have a : -3*t^2=x := by dsimp [t]; field_simp; linear_combination -h
  have b : 2*t^3=y := by dsimp [t]; field_simp; linear_combination -(y:ℚ)*h
  have dx : (3:ℤ)∣x := by
    have q := congrArg (Int.castRingHom (ZMod 3)) hz
    have e : (x:ZMod 3)=0 := (by decide +kernel : ∀ X Y : ZMod 3,4*X^3+27*Y^2=0 → X=0) _ _
      (by simpa using q)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
  obtain ⟨u,hu⟩ := dx; have r : t^2=(-u:ℤ) := by rw [hu] at a; push_cast at *; linarith
  have dr := congrArg Rat.den r; rw [Rat.den_pow,Rat.den_intCast] at dr
  have one : t.den=1 := by nlinarith [t.den_pos]
  have et := Rat.intCast_num_of_den_eq_one one; refine ⟨t.num,Prod.ext ?_ ?_⟩
  · change x= -3*t.num^2; exact_mod_cast (show (x:ℚ)= -3*(t.num:ℚ)^2 by rw [et]; exact a.symm)
  · change y=2*t.num^3; exact_mod_cast (show (y:ℚ)=2*(t.num:ℚ)^3 by rw [et]; exact b.symm)
private def singular := ((Finset.Icc (-20:ℤ) 20).image cusp).filter fun v => v≠0 ∧
    ¬divides 2 v ∧ ¬divides 3 v ∧ ¬divides 5 v
private lemma singSpec (v : ℤ × ℤ) : v ∈ singular ↔ v ∈ box \ bad
    ∧ 4 * v.1 ^ 3 + 27 * v.2 ^ 2 = 0 := by
  rw [singular,Finset.mem_filter,Finset.mem_image]; constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn,h2,h3,h5⟩; refine ⟨?_,by simp [cusp]; ring⟩
    have hv : cusp t∈box := by
      rw [box,mem]; refine ⟨hn,?_⟩
      exact (by decide +kernel : ∀ k∈Finset.Icc (-20:ℤ) 20, |(cusp k).1|≤1296 ∧
        |(cusp k).2|≤46656) t ht
    simp only [Finset.mem_sdiff,bad,Finset.mem_union,memM (by decide : 0<2),memM
      (by decide : 0<3),memM (by decide : 0<5)]; tauto
  · rintro ⟨hv,eq⟩; have h := (keep v).mp hv; have hh := h.1; rw [box,mem] at hh
    obtain ⟨t,rfl⟩ := param v eq hh.1; have l := hh.2.1; change |(-3*t^2)|≤1296 at l
    have tbd : -20≤t ∧ t≤20 := by
      rw [abs_le] at l
      constructor <;> by_contra! e <;> nlinarith [sq_nonneg (t-21),sq_nonneg (t+21),
        mul_self_le_mul_self (by decide : (0:ℤ)≤21) (show 21≤|t| by rw [le_abs]; omega),sq_abs t]
    exact ⟨⟨t,Finset.mem_Icc.mpr tbd,rfl⟩,hh.1,h.2 2 (by decide),h.2 3 (by decide),h.2 5
      (by decide)⟩
end
end WeightedSix
open WeightedSix

/-- **A weighted count of normalized short Weierstrass models at six.**
Let y²=x³+ax+b with integral coefficients and H=max(|a|³,|b|²)≤6¹², so |a|≤1296 and |b|≤46656.
An integral scaling multiplies a by d⁴ and b by d⁶. We call the equation normalized when no
prime simultaneously has p⁴ dividing a and p⁶ dividing b. This does not assert local minimality
of the Weierstrass equation at two or three. Of 241718520 nonzero normalized coefficient pairs,
exactly 26 satisfy 4a³+27b²=0. This leaves 241718494 nonsingular normalized models in the box.

Indeed only p=2,3,5 can occur. The overlap for 2 and 3 is the scaling by 6, while those for
2 and 5 or 3 and 5 are empty. The nonzero singular pairs are (−3t²,2t³) for 1≤|t|≤20;
exactly the squarefree parameters survive. Both coefficient axes are included in the count.

Source: Barry Mazur, *Elliptic curves, their companions, and their statistics*,
[pp. 4–6](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Elliptic-curves-their-companions-and-their-statistics.pdf#page=5).
The height ordering and scaling law are from the lecture; the finite count is derived here. -/
public theorem a_weighted_count_of_normalized_short_weierstrass_models_at_six :
    ∃ S T : Finset (ℤ×ℤ),(∀ v,v∈S ↔ v∈rect 1296 46656 ∧ normal v) ∧ S.card=241718520 ∧
      (∀ v,v∈T ↔ v∈S ∧ 4*v.1^3+27*v.2^2=0) ∧ T.card=26 ∧ (S \ T).card=241718494 := by
  have sub : singular ⊆ box \ bad := fun v h => ((singSpec v).mp h).1
  have sz : singular.card=26 := by decide +kernel
  exact ⟨box \ bad,singular,keep,count,singSpec,sz,by rw [Finset.card_sdiff_of_subset sub,count,sz]⟩
end MetaMathlibExt
