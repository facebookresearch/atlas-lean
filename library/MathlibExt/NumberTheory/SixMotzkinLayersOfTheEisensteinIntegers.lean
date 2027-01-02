/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LenstraEisen
open Finset QuadraticAlgebra
public abbrev E := QuadraticAlgebra ℤ (-1) (-1)
public abbrev n (z : E) := z.norm
private lemma n_eq (z : E) : n z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [n, QuadraticAlgebra.norm_def]; ring
private lemma npos (z : E) (h : z ≠ 0) : 0 < n z := by
  by_contra! ne; have t : z.re=0 ∧ z.im=0 := by
    rw [n_eq] at ne; constructor <;> nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]
  exact h (QuadraticAlgebra.ext t.1 t.2)
private def mult (z : E) := DistribSMul.toLinearMap ℤ E z
private lemma injMult (z : E) (h : z ≠ 0) : Function.Injective (mult z) := by
  intro u v eq; change z*u=z*v at eq
  have norm0 : (z*(u-v)).norm=0 := by rw [mul_sub,eq,sub_self,QuadraticAlgebra.norm_zero]
  rw [map_mul,mul_eq_zero] at norm0
  have nv (x : E) : x.norm = n x := rfl
  by_contra ne; exact norm0.elim (fun q => (npos z h).ne' ((nv z).symm.trans q))
    (fun q => (npos _ (sub_ne_zero.mpr ne)).ne' ((nv _).symm.trans q))
private abbrev space (z : E) := E ⧸ (mult z).range
private lemma quotientSize (z : E) (h : z ≠ 0) : Nat.card (space z) = (n z).natAbs := by
  have e := Submodule.natAbs_det_equiv (mult z).range (LinearEquiv.ofInjective (mult z)
    (injMult z h))
  change (LinearMap.det (mult z)).natAbs = _ at e; rw [←e]
  change (DistribSMul.toLinearMap ℤ E z).det.natAbs = _
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
public def covers (L : Set E) (z : E) := ∀ x : E, ∃ y ∈ L, z ∣ x-y
public def stage : ℕ → Set E
  | 0 => {0}
  | k+1 => stage k ∪ {z | z ≠ 0 ∧ covers (stage k) z}
public def layer (k : ℕ) := stage (k+1) \ stage k
private def rep (z x : E) : space z := Submodule.Quotient.mk x
private lemma same (z x y : E) : rep z x=rep z y ↔ z ∣ x-y := by
  unfold rep; rw [Submodule.Quotient.eq]; change (∃ t : E, z*t=x-y) ↔ ∃ t : E, x-y=z*t
  simp [eq_comm]
private lemma onto (z : E) : Function.Surjective (rep z) := Submodule.Quotient.mk_surjective _
private lemma small (L : Finset E) (z : E) (hz : z ≠ 0) (h : covers L z) :
    (n z).natAbs ≤ L.card := by
  let f (i : L) := rep z i.val
  have sur : Function.Surjective f := by
    intro x; obtain ⟨w,rfl⟩ := onto z x; obtain ⟨y,hy,dvd⟩ := h w
    exact ⟨⟨y,hy⟩,((same ..).mpr dvd).symm⟩
  simpa [quotientSize z hz] using Nat.card_le_card_of_surjective f sur
private def residue (z x : E) : ℤ × ℤ :=
  ((x.re*(z.re-z.im)+x.im*z.im) % n z, (x.im*z.re-x.re*z.im) % n z)
private lemma residue_eq (z x y : E) (hz : z ≠ 0) : residue z x = residue z y ↔ z ∣ x-y := by
  let a := x-y; let u := a.re*(z.re-z.im)+a.im*z.im; let v := a.im*z.re-a.re*z.im
  have hu : (x.re*(z.re-z.im)+x.im*z.im)-(y.re*(z.re-z.im)+y.im*z.im)=u := by simp [u,a]; ring
  have hv : (x.im*z.re-x.re*z.im)-(y.im*z.re-y.re*z.im)=v := by simp [v,a]; ring
  have mod {x y m : ℤ} : x%m=y%m ↔ m ∣ x-y := Int.emod_eq_emod_iff_emod_sub_eq_zero.trans
    Int.dvd_iff_emod_eq_zero.symm
  unfold residue; rw [Prod.mk.injEq,mod,mod,hu,hv]
  change _ ↔ z ∣ a; constructor
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩; refine ⟨⟨c,d⟩,?_⟩
    have nz := (npos z hz).ne'
    apply QuadraticAlgebra.ext
    · apply mul_left_cancel₀ nz; simp only [u,v,n_eq,QuadraticAlgebra.re_mul] at hc hd ⊢
      linear_combination z.re*hc-z.im*hd
    · apply mul_left_cancel₀ nz; simp only [u,v,n_eq,QuadraticAlgebra.im_mul] at hc hd ⊢
      linear_combination z.im*hc+(z.re-z.im)*hd
  · rintro ⟨t,ht⟩; dsimp only [u,v]; rw [ht]
    refine ⟨⟨t.re,?_⟩,⟨t.im,?_⟩⟩ <;> simp [n_eq] <;> ring
private lemma fullImage (L : Finset E) (z : E) (hz : z ≠ 0) :
    covers (↑L) z ↔ (L.image (residue z)).card=(n z).natAbs := by
  classical
  have pos : 0 < Nat.card (space z) := by
    rw [quotientSize z hz]; exact Int.natAbs_pos.mpr (npos z hz).ne'
  let _ : Finite (space z) := (Nat.card_pos_iff.mp pos).2
  let _ := Fintype.ofFinite (space z)
  have bij : (L.image (rep z)).card = (L.image (residue z)).card := by
    let chooseRep (x : L.image (rep z)) := (mem_image.mp x.property).choose
    have spec (x : L.image (rep z)) : chooseRep x ∈ L ∧ rep z (chooseRep x) = x.val :=
      (mem_image.mp x.property).choose_spec
    let g (x : L.image (rep z)) := residue z (chooseRep x)
    have eq : (univ.image g) = L.image (residue z) := by
      ext t; constructor
      · intro h; obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨_,(spec u).1,rfl⟩
      · intro h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        let a : L.image (rep z) := ⟨_,mem_image_of_mem _ hu⟩
        exact mem_image.mpr ⟨a,mem_univ _,(residue_eq _ _ _ hz).mpr ((same ..).mp (spec a).2)⟩
    have gi : Function.Injective g := by
      intro a b h; apply Subtype.ext
      exact (spec a).2.symm.trans (((same ..).mpr ((residue_eq _ _ _ hz).mp h)).trans (spec b).2)
    rw [←eq, card_image_of_injective _ gi]; simp
  rw [←bij,←quotientSize z hz,Nat.card_eq_fintype_card,Finset.card_eq_iff_eq_univ]
  constructor
  · intro h; apply eq_univ_of_forall; intro a; obtain ⟨x,rfl⟩ := onto z a; obtain ⟨y,hy,e⟩ := h x
    exact mem_image.mpr ⟨y,hy,((same ..).mpr e).symm⟩
  · intro eq x
    obtain ⟨y,hy,e⟩ := mem_image.mp (eq ▸ mem_univ (rep z x) : rep z x ∈ L.image (rep z))
    exact ⟨y,hy,(same ..).mp e.symm⟩
private structure Rect where
  d : ℕ
  g : ℕ
  w : ℕ
  deriving DecidableEq
private abbrev Cell (b : Rect) := Fin b.d × Fin b.g
private def pt (x y : ℕ) : E := ⟨(x:ℤ)-42,(y:ℤ)-42⟩
private def lift (b : Rect) (j : Cell b) : E := pt j.1.val j.2.val
private def hcol (b : Rect) : E := ⟨b.d,0⟩
private def vcol (b : Rect) : E := ⟨-(b.w:ℤ),b.g⟩
private def valid (z : E) (b : Rect) :=
  0<b.d ∧ 0<b.g ∧ b.d*b.g=(n z).natAbs ∧
    residue z (hcol b) = residue z 0 ∧ residue z (vcol b) = residue z 0
private instance valDec (z : E) (b : Rect) : Decidable (valid z b) := by
  unfold valid; infer_instance
private def key (b : Rect) (x y : ℕ) := (y%b.g)*b.d+(x+y/b.g*b.w)%b.d
private def keyI (b : Rect) (x : E) (d : 0 < b.d) (g : 0 < b.g) : Cell b :=
  let y := x.im + 42
  let u := x.re + 42 + (y/b.g)*b.w
  (⟨(u%b.d).toNat,by have := Int.emod_lt_of_pos u (show (0:ℤ)<b.d by exact_mod_cast d); omega⟩,
   ⟨(y%b.g).toNat,by have := Int.emod_lt_of_pos y (show (0:ℤ)<b.g by exact_mod_cast g); omega⟩)
private lemma recenter (b : Rect) (x : E) (d : 0 < b.d) (g : 0 < b.g) :
    x-lift b (keyI b x d g) =
    ((x.re+42+((x.im+42)/b.g)*b.w)/b.d) • hcol b + ((x.im+42)/b.g) • vcol b := by
  have gd : (b.g:ℤ) ≠ 0 := by exact_mod_cast g.ne'
  have dd : (b.d:ℤ) ≠ 0 := by exact_mod_cast d.ne'
  let y := x.im+42
  let a := x.re+42+(y/b.g)*b.w
  have h1 := Int.emod_add_mul_ediv a (b.d:ℤ)
  have h2 := Int.emod_add_mul_ediv y (b.g:ℤ)
  apply QuadraticAlgebra.ext
  · change x.re-(((a%b.d).toNat:ℤ)-42) = (a/b.d)*(b.d:ℤ)+(y/b.g)*(-(b.w:ℤ))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ dd)]; dsimp [a] at h1 ⊢; linarith only [h1]
  · change x.im-(((y%b.g).toNat:ℤ)-42) = (a/b.d)*0+(y/b.g)*(b.g:ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ gd)]; dsimp [y] at h2 ⊢; linarith only [h2]
private lemma reduced (z : E) (hz : z ≠ 0) (b : Rect) (v : valid z b) (x : E) :
    rep z x = rep z (lift b (keyI b x v.1 v.2.1)) := by
  apply (same ..).mpr; rw [recenter]
  have h0 : z ∣ hcol b := by simpa only [sub_zero] using (residue_eq _ _ _ hz).mp v.2.2.2.1
  have h1 : z ∣ vcol b := by simpa only [sub_zero] using (residue_eq _ _ _ hz).mp v.2.2.2.2
  simp only [zsmul_eq_mul]; exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
private lemma inject (z : E) (hz : z ≠ 0) (b : Rect) (v : valid z b) :
    Function.Injective (fun j : Cell b => rep z (lift b j)) := by
  let f (j : Cell b) := rep z (lift b j)
  have sur : Function.Surjective f := by
    intro t; obtain ⟨x,rfl⟩ := onto z t; exact ⟨_,(reduced z hz b v x).symm⟩
  let _ : Finite (space z) := Finite.of_surjective _ sur
  let _ := Fintype.ofFinite (space z)
  apply ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,?_⟩).1
  rw [←Nat.card_eq_fintype_card (α := space z),quotientSize z hz]; simpa using v.2.2.1
private lemma cellPoint (b : Rect) (hd : 0 < b.d) (hg : 0 < b.g) (i j : ℕ) :
    ((keyI b (pt i j) hd hg).2.val * b.d + (keyI b (pt i j) hd hg).1.val) = key b i j := by
  dsimp only [keyI,pt,key]; simp only [sub_add_cancel,←Int.natCast_ediv,←Int.natCast_emod,
    ←Int.natCast_mul,←Int.natCast_add,Int.toNat_natCast]
private lemma cellUnique (b : Rect) {i j : Cell b} :
    i.2.val*b.d+i.1.val = j.2.val*b.d+j.1.val → i=j := by
  intro eq; have hd : 0 < b.d := Nat.zero_lt_of_lt i.1.isLt
  have y := congrArg (· / b.d) eq; have x := congrArg (· % b.d) eq
  simp only [Nat.mul_comm _ b.d,Nat.mul_add_div hd, Nat.div_eq_of_lt i.1.isLt,
    Nat.div_eq_of_lt j.1.isLt,add_zero] at y
  simp only [Nat.mul_comm _ b.d,Nat.mul_add_mod,Nat.mod_eq_of_lt i.1.isLt,Nat.mod_eq_of_lt
    j.1.isLt] at x
  exact Prod.ext (Fin.ext x) (Fin.ext y)
private structure Band where
  y : ℕ
  x : ℕ
  len : ℕ
  deriving DecidableEq
private def segment (s : Band) := (List.range s.len).map (fun k => pt (s.x+k) s.y)
private def points (ss : List Band) := ss.flatMap segment
private def region (ss : List Band) := (points ss).toFinset
private lemma region_iff (ss : List Band) (u : E) : u∈region ss ↔
    ∃ s ∈ ss, ∃ k < s.len, pt (s.x+k) s.y = u := by simp [region,points,segment]
private def code (b : Rect) (s : Band) (j : ℕ) := key b (s.x+j) s.y
private lemma coverage (b : Rect) (z : E) (nz : z ≠ 0) (v : valid z b) (ss : List Band) :
    covers (region ss) z ↔ ∀ i < b.d*b.g, ∃ s ∈ ss, ∃ k < s.len, code b s k=i := by
  have h := inject z nz b v
  constructor
  · intro cover i hi
    let u : Cell b := (⟨i%b.d,Nat.mod_lt _ v.1⟩,⟨i/b.d,(Nat.div_lt_iff_lt_mul v.1).mpr
      (by simpa [mul_comm] using hi)⟩)
    obtain ⟨x,hx,q⟩ := cover (lift b u); obtain ⟨s,hs,k,hk,rfl⟩ := (region_iff ..).mp hx
    have eq := h (((same ..).mpr q).trans (reduced z nz b v _))
    refine ⟨s,hs,k,hk,?_⟩; unfold code; rw [←cellPoint b v.1 v.2.1,←eq]; exact Nat.div_add_mod' ..
  · intro cover x
    let u := keyI b x v.1 v.2.1
    have hi : u.2.val*b.d+u.1.val < b.d*b.g := by
      calc _ < u.2.val*b.d+b.d := Nat.add_lt_add_left u.1.isLt _
           _ = b.d*(u.2.val+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ u.2.isLt
    obtain ⟨s,hs,k,hk,e⟩ := cover _ hi
    have q : keyI b (pt (s.x+k) s.y) v.1 v.2.1 = u := cellUnique _ ((cellPoint ..).trans e)
    refine ⟨_,(region_iff ..).mpr ⟨s,hs,k,hk,rfl⟩,(same ..).mp ?_⟩
    exact (reduced z nz b v x).trans ((congrArg (fun t => rep z (lift b t)) q.symm).trans
      (reduced z nz b v _).symm)
private def bits (l : ℕ) := 2^l-1
private def cyc (d a l : ℕ) :=
  let h := bits (min l d) <<< (a%d)
  (h ||| (h >>> d)) % (2^d)
private lemma cyclic (d a l i : ℕ) (hd : 0 < d) :
    (cyc d a l).testBit i = true ↔ ∃ k < l, (a+k)%d=i := by
  simp only [cyc,bits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq]
  have ha := Nat.mod_lt a hd
  constructor
  · rintro ⟨hi, ⟨le,h⟩|⟨le,h⟩⟩
    · refine ⟨i-a%d, by omega, ?_⟩
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show i-a%d<d by omega),
        show a%d+(i-a%d)=i by omega,Nat.mod_eq_of_lt hi]
    · refine ⟨(d+i)-a%d,by omega,?_⟩
      rw [Nat.add_mod,Nat.mod_eq_of_lt (show d+i-a%d<d by omega),
        show a%d+(d+i-a%d)=d+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi]
  · rintro ⟨k,hk,rfl⟩
    refine ⟨Nat.mod_lt _ hd,?_⟩
    have hm := Nat.mod_lt k hd; have hl := Nat.mod_le k d
    rw [Nat.add_mod a k]
    by_cases e : a%d+k%d < d
    · rw [Nat.mod_eq_of_lt e]; left; omega
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ a%d+k%d),
        Nat.mod_eq_of_lt (show a%d+k%d-d < d by omega)]; right; omega
private def mask (b : Rect) (s : Band) :=
  (cyc b.d (s.x+s.y/b.g*b.w) s.len) <<< ((s.y%b.g)*b.d)
private lemma mask_eq (b : Rect) (s : Band) (i : ℕ) (d : 0 < b.d) :
    (mask b s).testBit i=true ↔ ∃ k < s.len, code b s k=i := by
  unfold mask; rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,cyclic _ _ _ _ d]
  constructor
  · rintro ⟨lo,k,hk,h⟩; refine ⟨k,hk,?_⟩; unfold code key
    rw [show s.x+k+s.y/b.g*b.w=(s.x+s.y/b.g*b.w)+k by omega,h]; omega
  · rintro ⟨k,hk,rfl⟩; unfold code key
    refine ⟨by omega,k,hk,?_⟩
    rw [show s.x+s.y/b.g*b.w+k=s.x+k+s.y/b.g*b.w by omega]; omega
private def unionMask (b : Rect) : List Band → ℕ
  | [] => 0
  | s::ss => mask b s ||| unionMask b ss
private lemma membership (b : Rect) (ss : List Band) (i : ℕ) (d : 0 < b.d) :
    (unionMask b ss).testBit i=true ↔ ∃ s ∈ ss, ∃ k < s.len, code b s k=i := by
  induction ss with
  | nil => simp [unionMask]
  | cons s ss ih => simp only [unionMask,Nat.testBit_or,Bool.or_eq_true,mask_eq _ _ _ d,ih,
      List.mem_cons]; grind
private def complete (b : Rect) (ss : List Band) := unionMask b ss = bits (b.d*b.g)
private instance completeDec (b : Rect) (ss : List Band) : Decidable (complete b ss) := by
  unfold complete; infer_instance
private lemma complete_iff (z : E) (nz : z ≠ 0) (b : Rect) (v : valid z b) (ss : List Band) :
    complete b ss ↔ covers (region ss) z := by
  rw [coverage b z nz v ss]; constructor
  · intro h i hi; apply (membership b ss i v.1).mp
    change unionMask b ss = _ at h; rw [h,bits,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  · intro h; apply Nat.eq_of_testBit_eq; intro i; rw [bits,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < b.d*b.g
    · simpa [hi] using (membership b ss i v.1).mpr (h i hi)
    · simp only [hi,decide_false]; apply Bool.eq_false_iff.mpr; intro yes
      obtain ⟨s,_,k,_,rfl⟩ := (membership b ss i v.1).mp yes
      apply hi; unfold code key
      have d := Nat.mod_lt (s.x+k+s.y/b.g*b.w) v.1; have g := Nat.mod_lt s.y v.2.1
      calc _ < (s.y%b.g)*b.d+b.d := Nat.add_lt_add_left d _
           _ = b.d*((s.y%b.g)+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ g
public abbrev K := Fin 6
private abbrev S := Fin 7
private abbrev G := Fin 7225
private def atGrid (i : G) := pt (i.val/85) (i.val%85)
private def bounded (z : E) := -42 ≤ z.re ∧ z.re ≤ 42 ∧ -42 ≤ z.im ∧ z.im ≤ 42
private lemma gridAll (z : E) (h : bounded z) : ∃ i : G, atGrid i=z := by
  obtain ⟨a,b,c,d⟩ := h; let x := (z.re+42).toNat; let y := (z.im+42).toNat
  have hx : x < 85 := by dsimp [x]; omega
  have hy : y < 85 := by dsimp [y]; omega
  let i : G := ⟨85*x+y,by omega⟩
  exact ⟨i,by apply QuadraticAlgebra.ext <;> dsimp [atGrid,pt,i,x,y] <;> omega⟩
private lemma gridInj : Function.Injective atGrid := by
  intro i j eq; have a := congrArg QuadraticAlgebra.re eq; have b := congrArg QuadraticAlgebra.im eq
  dsimp [atGrid,pt] at a b; apply Fin.ext; omega
private def set0 : List Band := [
    ⟨42,42,1⟩]
private def set1 : List Band := [
    ⟨41,41,2⟩, ⟨42,41,3⟩, ⟨43,42,2⟩]
private def set2 : List Band := [
    ⟨39,40,2⟩, ⟨40,39,5⟩, ⟨41,39,6⟩, ⟨42,40,5⟩, ⟨43,40,6⟩,
    ⟨44,41,5⟩, ⟨45,43,2⟩]
private def set3 : List Band := [
    ⟨36,37,2⟩, ⟨36,40,2⟩, ⟨37,36,8⟩, ⟨38,36,9⟩, ⟨39,37,8⟩,
    ⟨40,36,11⟩, ⟨41,36,12⟩, ⟨42,37,11⟩, ⟨43,37,12⟩, ⟨44,38,11⟩,
    ⟨45,40,8⟩, ⟨46,40,9⟩, ⟨47,41,8⟩, ⟨48,43,2⟩, ⟨48,46,2⟩]
private def set4 : List Band := [
    ⟨30,34,2⟩, ⟨30,37,2⟩, ⟨31,33,8⟩, ⟨32,33,9⟩, ⟨33,31,2⟩,
    ⟨33,34,8⟩, ⟨33,43,2⟩, ⟨34,30,17⟩, ⟨35,30,18⟩, ⟨36,31,17⟩,
    ⟨37,30,20⟩, ⟨38,30,21⟩, ⟨39,31,20⟩, ⟨40,31,21⟩, ⟨41,32,20⟩,
    ⟨42,34,17⟩, ⟨43,33,20⟩, ⟨44,33,21⟩, ⟨45,34,20⟩, ⟨46,34,21⟩,
    ⟨47,35,20⟩, ⟨48,37,17⟩, ⟨49,37,18⟩, ⟨50,38,17⟩, ⟨51,40,2⟩,
    ⟨51,43,8⟩, ⟨51,52,2⟩, ⟨52,43,9⟩, ⟨53,44,8⟩, ⟨54,46,2⟩,
    ⟨54,49,2⟩]
private def set5 : List Band := [
    ⟨21,25,2⟩, ⟨21,28,2⟩, ⟨21,34,2⟩, ⟨21,37,2⟩, ⟨22,24,8⟩,
    ⟨22,33,8⟩, ⟨23,24,18⟩, ⟨24,22,2⟩, ⟨24,25,8⟩, ⟨24,34,8⟩,
    ⟨24,43,2⟩, ⟨25,21,26⟩, ⟨26,21,27⟩, ⟨27,22,26⟩, ⟨28,21,29⟩,
    ⟨29,21,30⟩, ⟨30,22,29⟩, ⟨31,22,30⟩, ⟨32,23,29⟩, ⟨33,22,2⟩,
    ⟨33,25,26⟩, ⟨33,52,2⟩, ⟨34,21,35⟩, ⟨35,21,36⟩, ⟨36,22,35⟩,
    ⟨37,21,38⟩, ⟨38,21,39⟩, ⟨39,22,38⟩, ⟨40,22,39⟩, ⟨41,23,38⟩,
    ⟨42,25,35⟩, ⟨43,24,38⟩, ⟨44,24,39⟩, ⟨45,25,38⟩, ⟨46,25,39⟩,
    ⟨47,26,38⟩, ⟨48,28,35⟩, ⟨49,28,36⟩, ⟨50,29,35⟩, ⟨51,31,2⟩,
    ⟨51,34,26⟩, ⟨51,61,2⟩, ⟨52,33,29⟩, ⟨53,33,30⟩, ⟨54,34,29⟩,
    ⟨55,34,30⟩, ⟨56,35,29⟩, ⟨57,37,26⟩, ⟨58,37,27⟩, ⟨59,38,26⟩,
    ⟨60,40,2⟩, ⟨60,43,8⟩, ⟨60,52,8⟩, ⟨60,61,2⟩, ⟨61,43,18⟩,
    ⟨62,44,8⟩, ⟨62,53,8⟩, ⟨63,46,2⟩, ⟨63,49,2⟩, ⟨63,55,2⟩,
    ⟨63,58,2⟩]
private def set6 : List Band := [
    ⟨3,16,2⟩, ⟨3,19,2⟩, ⟨3,25,2⟩, ⟨3,28,2⟩, ⟨4,15,8⟩,
    ⟨4,24,8⟩, ⟨5,15,18⟩, ⟨6,13,2⟩, ⟨6,16,8⟩, ⟨6,25,8⟩,
    ⟨6,34,2⟩, ⟨7,12,26⟩, ⟨8,12,27⟩, ⟨9,13,26⟩, ⟨10,12,29⟩,
    ⟨11,12,30⟩, ⟨12,7,2⟩, ⟨12,10,2⟩, ⟨12,13,29⟩, ⟨12,43,2⟩,
    ⟨12,46,2⟩, ⟨13,6,44⟩, ⟨14,6,45⟩, ⟨15,4,2⟩, ⟨15,7,8⟩,
    ⟨15,16,26⟩, ⟨15,43,8⟩, ⟨15,52,2⟩, ⟨16,3,53⟩, ⟨17,3,54⟩,
    ⟨18,4,53⟩, ⟨19,3,56⟩, ⟨20,3,57⟩, ⟨21,4,56⟩, ⟨22,4,57⟩,
    ⟨23,5,56⟩, ⟨24,4,2⟩, ⟨24,7,53⟩, ⟨24,61,2⟩, ⟨25,3,62⟩,
    ⟨26,3,63⟩, ⟨27,4,62⟩, ⟨28,3,65⟩, ⟨29,3,66⟩, ⟨30,4,65⟩,
    ⟨31,4,66⟩, ⟨32,5,65⟩, ⟨33,7,62⟩, ⟨34,6,65⟩, ⟨35,6,66⟩,
    ⟨36,7,65⟩, ⟨37,7,66⟩, ⟨38,8,65⟩, ⟨39,10,62⟩, ⟨40,10,63⟩,
    ⟨41,11,62⟩, ⟨42,13,2⟩, ⟨42,16,53⟩, ⟨42,70,2⟩, ⟨43,12,62⟩,
    ⟨44,12,63⟩, ⟨45,13,62⟩, ⟨46,12,65⟩, ⟨47,12,66⟩, ⟨48,13,65⟩,
    ⟨49,13,66⟩, ⟨50,14,65⟩, ⟨51,16,62⟩, ⟨52,15,65⟩, ⟨53,15,66⟩,
    ⟨54,16,65⟩, ⟨55,16,66⟩, ⟨56,17,65⟩, ⟨57,19,62⟩, ⟨58,19,63⟩,
    ⟨59,20,62⟩, ⟨60,22,2⟩, ⟨60,25,53⟩, ⟨60,79,2⟩, ⟨61,24,56⟩,
    ⟨62,24,57⟩, ⟨63,25,56⟩, ⟨64,25,57⟩, ⟨65,26,56⟩, ⟨66,28,53⟩,
    ⟨67,28,54⟩, ⟨68,29,53⟩, ⟨69,31,2⟩, ⟨69,34,8⟩, ⟨69,43,26⟩,
    ⟨69,70,8⟩, ⟨69,79,2⟩, ⟨70,34,45⟩, ⟨71,35,44⟩, ⟨72,37,2⟩,
    ⟨72,40,2⟩, ⟨72,43,29⟩, ⟨72,73,2⟩, ⟨72,76,2⟩, ⟨73,43,30⟩,
    ⟨74,44,29⟩, ⟨75,46,26⟩, ⟨76,46,27⟩, ⟨77,47,26⟩, ⟨78,49,2⟩,
    ⟨78,52,8⟩, ⟨78,61,8⟩, ⟨78,70,2⟩, ⟨79,52,18⟩, ⟨80,53,8⟩,
    ⟨80,62,8⟩, ⟨81,55,2⟩, ⟨81,58,2⟩, ⟨81,64,2⟩, ⟨81,67,2⟩]
private def bands : S → List Band := ![set0,set1,set2,set3,set4,set5,set6]
local macro "natPieces%[" xs:num,* "]" : term => do
  let n := xs.getElems.foldr (fun x t => x.getNat + (t <<< 192)) 0
  return Lean.quote n
private def stageWord0 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1000000000000000000000000000000000000000]
private def stageWord1 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3800000000000000000000c00000000000000000,
  0x6000000000000]
private def stageWord2 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xf80000000000000000000180000000000000000000000,
  0x7c00000000000000000003f00000000000000000,
  0x3e00000000000000000001f800000000000,
  0x30000000]
private def stageWord3 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1fe000000000000000000036000000,
  0x7ff0000000000000000000ff00000000000000000007fc,
  0x3ff8000000000000000001ffe0000000000000000,
  0x1ffc000000000000000000fff00000000000,
  0x7fc0000000000000000001fe000000,
  0xd80000000000000000000ff0]
private def stageWord4 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xff00000000000000000001b0000000000000000000000,
  0x37fb0000000000000000003fe0000000000000000,
  0x7fffe00000000000000001ffff0000000000,
  0xf00000000000000007ffff80000000000000000ffff80000,
  0xfffff80000000000000003ffffc0000000000000001ffff,
  0x1ffff00000000000000001ffffe000000000000000,
  0x3ffffe0000000000000000fffff0000000000,
  0xc0000000000000001fffff00000000000000007ffff80000,
  0xffffc00000000000000003fffe00000000000000003ffff,
  0x1bfd800000000000000001ffff0000000000000000,
  0x1fe0000000000000000000ff800000000000,
  0x1b0000000]
private def stageWord5 : ℕ := natPieces%[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x7fbfc00000000000000000d86c00000000000000000000,
  0x1bfdfec0000000000000001ffff800000000000000,
  0x3ffffff800000000000000ffffffc00000000,
  0xffc00000000000003ffffffe000000000000007fffffe000,
  0x7ffffffe00000000000001fffffff00000000000000fffff,
  0x6ffffffd80000000000000fffffff80000000000000,
  0xfffffffff0000000000003ffffffff80000000,
  0xfff800000000000fffffffffc000000000001ffffffffc00,
  0xffffffffc000000000007ffffffffe000000000003ffffff,
  0x3ffffffff8000000000003fffffffff000000000001f,
  0x7fffffffff000000000001fffffffff80000000,
  0xffe000000000003fffffffff800000000000fffffffffc00,
  0xfffffffe0000000000007ffffffff0000000000007ffffff,
  0x37fffffec0000000000003ffffffff8000000000001f,
  0xfffffffc00000000000003ffffffe000000000,
  0xf800000000000007ffffffe00000000000001fffffff0000,
  0xffffff800000000000000ffffffc00000000000000ffffff,
  0x6ff7fb0000000000000007fffffe000000000000003,
  0x7fbfc00000000000000003ffff00000000000,
  0x6c36000000]
private def stageWord6 : ℕ := natPieces%[
  0x0,
  0xff7f800000000000000001b0d80000000000000000000,
  0x37fbfd80000000000000003ffff00000000000000,
  0x7ffffff000000000000001ffffff80000000,
  0xfff800000000000007ffffffc00000000000000ffffffc00,
  0xffffffffff80000000000dbffffffed8000000000001ffff,
  0x1bfdffffffbfd8000000001fffffffffff00000000007,
  0xc00000003fffffffffffff00000000fffffffffffff80000,
  0xffffff80000003fffffffffffffc00000007ffffffffffff,
  0xfffffffffffc0000001fffffffffffffe0000000ffffffff,
  0x6fffffffffffffb0000000ffffffffffffff00000007ff,
  0xf800000fffffffffffffffe000003fffffffffffffff0000,
  0xfffffff00000ffffffffffffffff800001ffffffffffffff,
  0xffffffffffff800007fffffffffffffffc00003fffffffff,
  0x3fffffffffffffff000003fffffffffffffffe00001ffff,
  0xf800007fffffffffffffffe00001ffffffffffffffff0000,
  0xffffffc00003ffffffffffffffff00000fffffffffffffff,
  0xfffffffffffc000007ffffffffffffffe000007fffffffff,
  0x37ffffffffffffd8000003fffffffffffffff000001ffff,
  0xc000007fffffffffffffff000001fffffffffffffff80000,
  0xffffff800007fffffffffffffffc00000fffffffffffffff,
  0xfffffffffffc00003fffffffffffffffe00001ffffffffff,
  0x1fffffffffffffff800001ffffffffffffffff00000fffff,
  0xc00003ffffffffffffffff00000ffffffffffffffff80000,
  0xfffffe00001ffffffffffffffff800007fffffffffffffff,
  0xffffffffffe000003fffffffffffffff000003ffffffffff,
  0x1bffffffffffffec000001fffffffffffffff800000fffff,
  0x7fffffffffffffc0000001fffffffffffffe000000,
  0xffff80000003fffffffffffffe0000000ffffffffffffff0,
  0xfffffffff800000007ffffffffffffc00000007fffffffff,
  0x37fbffffff7fb000000003ffffffffffffe00000001ffff,
  0x3ffffffffffc0000000001fffffffffff00000000,
  0xc00000000000003fffffff00000000000036fffffffb6000,
  0xfffffc000000000000007fffffe000000000000007ffffff,
  0x37fbfd8000000000000003ffffff000000000000001f,
  0x3fdfe00000000000000001ffff800000000000,
  0x361b0000000]
private def stageWord (k : S) :=
  if k.val < 3 then
    if k.val < 1 then stageWord0 else if k.val < 2 then stageWord1 else stageWord2
  else if k.val < 5 then
    if k.val < 4 then stageWord3 else stageWord4
  else if k.val < 6 then stageWord5 else stageWord6
private def rowWord (k : S) (y : ℕ) := (stageWord k >>> (85*y)) % (2^85)
private def markedAt (k : S) (x y : ℕ) := (rowWord k y).testBit x
private def bandRow (y : ℕ) : List Band → ℕ
  | [] => 0
  | s::ss => (if s.y=y then (bits s.len <<< s.x) else 0) ||| bandRow y ss
private lemma bandHit (ss : List Band) (x y : ℕ) : (bandRow y ss).testBit x = true ↔
    ∃ s ∈ ss, s.y=y ∧ s.x ≤ x ∧ x < s.x+s.len := by
  induction ss with
  | nil => simp [bandRow]
  | cons s ss ih =>
    simp only [bandRow,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    by_cases h : s.y=y <;> simp [h,bits,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]; grind
private lemma pt_inj (x y a b : ℕ) : pt x y=pt a b ↔ x=a ∧ y=b := by
  constructor
  · intro e; have h := congrArg QuadraticAlgebra.re e; have k := congrArg QuadraticAlgebra.im e
    exact ⟨by change (x:ℤ)-42=(a:ℤ)-42 at h; omega,by change (y:ℤ)-42=(b:ℤ)-42 at k; omega⟩
  · rintro ⟨rfl,rfl⟩; rfl
private lemma bandEq (k : S) (x y : ℕ) (hy : y < 85) : pt x y ∈ region (bands k) ↔ markedAt k x
    y := by
  have eq := (by decide +kernel : ∀ k : S, ∀ y : Fin 85,
    bandRow y.val (bands k) = rowWord k y.val) k ⟨y,hy⟩
  unfold markedAt; rw [←eq,bandHit,region_iff]; simp only [pt_inj]
  constructor
  · rintro ⟨s,hs,j,hj,h,rfl⟩; exact ⟨s,hs,rfl,by omega,by omega⟩
  · rintro ⟨s,hs,rfl,a,b⟩; exact ⟨s,hs,x-s.x,by omega,by omega,rfl⟩
private lemma contained (k : S) (z : E) (h : z ∈ region (bands k)) : bounded z := by
  obtain ⟨s,hs,j,hj,rfl⟩ := (region_iff ..).mp h
  have t := (by decide +kernel : ∀ k : S, ∀ s ∈ bands k, s.y < 85 ∧ s.x+s.len ≤ 85) k s hs
  unfold bounded pt; dsimp only; omega
private lemma gridMembership (k : S) (i : G) : atGrid i ∈ region (bands k) ↔ markedAt k
    (i.val/85) (i.val%85) := bandEq _ _ _ (Nat.mod_lt _ (by decide))
private def which (k : S) (i : G) := (stageWord k).testBit (85*(i.val%85)+(i.val/85))
private lemma which_eq (k : S) (i : G) : which k i=markedAt k (i.val/85) (i.val%85) := by
  have h : i.val/85 < 85 := by have := i.isLt; omega
  simp only [which,markedAt,rowWord,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
    Nat.testBit_shiftRight]
private def up (k : K) : S := ⟨k.val+1,by omega⟩
private def down (k : K) : S := ⟨k.val,by omega⟩
public def sizeBefore : K → ℕ := ![1,7,31,115,391,1267]
private lemma boundCount (k : K) : (region (bands (down k))).card ≤ sizeBefore k := by
  apply le_trans (List.toFinset_card_le _); fin_cases k <;> decide +kernel
private lemma limit (z : E) (nz : z ≠ 0) (sz : (n z).natAbs ≤ 1267) : bounded z := by
  have p := npos z nz; have h : n z ≤ 1267 := by omega
  unfold bounded; rw [n_eq] at h
  constructor
  · by_contra! bad; nlinarith [sq_nonneg (2*z.im-z.re)]
  constructor
  · by_contra! bad; nlinarith [sq_nonneg (2*z.im-z.re)]
  constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2*z.re-z.im)]
private abbrev U := Fin 1764
private def lead (u : U) : E := ⟨(u.val/42 : ℕ),(u.val%42 : ℕ)⟩
private def orientationPart0 : Array ℕ := #[0,0,0,0,0,
    40210940430565485916857867325374494154859084775424,
    39868233647130689802023744258445429575388191192799,
    39525526863584606069372171850187581090075612970704,260348479776212351179949761,0,0,
    39137125842232377839033717076285090104878997438464,
    38794419058686294106382150712570837654742112763568,
    38451712275140210373730578304312989169429534541473,15142514626194,0]
private def orientationPart1 : Array ℕ := #[0,38063311253787982143392129574954094219073617780736,
    37720604470241898410740557166696245734096034334337,
    40233307402660874195754359661786566104370694557298,0,0,
    36464481703894482530122767524842312696637264232448,
    36989496665343586447750536029079502298762534127201,
    36646789881797502715098963620821653813449955905106,
    2285700048559095262600061905016067651,0,0,
    36258388860445226459198259199247678717186380136448,
    35915682076899190752108942483204910378116455697970,
    35572975293353107019457370074947061892803877475875,129853182228047475023380]
private def orientationPart2 : Array ℕ := #[0,0,35184574272000878789118921342932052814149472090112,
    34841867488454795056467348937330318457470377268739,
    37286029080506086971255641402309654088656406683124,7377102474,0,
    36533023060603695380528033296432701434812451258368,
    34110759683556483093477327799713575022136730275348,
    33768052900010399360825755391455726536824298839508,
    19600546454772503549070090438358190314497123781,0,0,
    33379272809678981383167354305904119968671220105216,
    33036945095112087397835734253838983101490798632372,
    32694238311566003665184161845581134616178220410277]
private def orientationPart3 : Array ℕ := #[1113527937093045511720094472646038,0,0,
    32305837290213775413932271291314002489057941524480,
    31963130506667691702194140707964391180844720203141,
    34338750758351299746756923142832742072942118808950,63260688543592324617,0,
    36601564417312908230933299068023090172987638284288,
    31232022701769379739204119570346495000375544735255,
    30889315918223296006552547162089799260198641773910,
    38154219794806801619127251177623780645831155791175,3593904,0,
    31712280972057750914330793048704995440698918436864,
    30158208113324984043562526024473055824865141503297]
private def orientationPart4 : Array ℕ := #[29815501329778900310910953616215207339552563344679,
    9548790613117646759303241571952553473129752,0,0,
    29427100145123107587318435585090701299979228948480,
    29084393524880588347920932478598463904219063137543,
    31391472436196512522258204883355830057227830934776,542476268236226350409541588360,0,
    36670105774022121081338564839613478911162825310208,
    28353285719982276384921938244263139272061468245530,
    28010578936436192652279338932723871983572984708312,
    35206941456310481518323728920174935095706835633353,30818604957224495,0,
    31780822328766967660861107530356456998568036663296]
private def orientationPart5 : Array ℕ := #[27279471131537880689289317795107128055778769423684,
    26936764347991796956637745386849280062926906279081,
    39022410313123547075177906113433337931878619204762,1750,0,
    26891538883509506408365341172608576527265399455744,
    26205656543093484993647724249232536627593406071918,
    28444194114041725297759486623878918041513543060602,
    4651856397761673349626230855472943566087,0,
    36738647130731333931743830611203867649338012336128,
    25474548738126073980857159005154345520802099598877,
    25131841954649089298006130703357944706947327642714,
    32259663117814161417520206662726089545582515475531,264276232147821812524172718,0]
private def orientationPart6 : Array ℕ := #[31849363685476184407391422012007918556437154889728,
    24400734149750777335016105789104521049973952406855,
    24058027366204693602364537157483352786301249213483,
    36075131974627226974374383402415840958190459083804,15013770427989,0,
    26960080240218723154895655654260146224327915100160,
    23326919561306381639374516019866609350761666196593,
    25496915791886938073260768364402006025799255186428,
    39890600831440292531228556214353220761337268110470,0,
    36807188487440546782149096382794256387513199362048,
    22070796794961261902399889296448174500535132466720,
    22253104972861985943732922473992017430321670577116,
    29312384779317841316716684405277243995458195317709,
    2266219423321286983672571185127406893]
private def orientationPart7 : Array ℕ := #[0,31917905042185401153921736493659380114306273116160,
    21521997167963645435805889194529865478092112854346,
    21179290384417590248091328928117425509675592147885,
    33127853636130906873570860691398343984502298962846,128745836887658070013396,0,
    27028621596927939901425970135911715921390430744576,
    20448182579519278285101307788951913286098168728692,
    22549637469732150848762050104925094010084967312254,
    36943322492943972430425033503335723787649095400453,7314157179,
    36875729844149759632554362154384645125688386387968,
    22139338151670478648930203778099744197597648111139,
    19374367991074882589459714244626090153695929670558,
    26365106440821521215913162147828398445333875159887]
private def orientationPart8 : Array ℕ := #[19433209158119142351491603306714417886679970988,0,
    31986446398894617900452050975310841672175391342592,
    18643048454494034240347324526470479726914426180941,
    18300553402630486893818120698751498233049935082287,
    30180575297634586772767337980380847010814138841888,1104015913048343213915019206716755,
    0,27097162953637156647956284617563285618452946388992,
    17569445597732174919426681780928815425692486493303,
    19602359147577363624263331845448181994370679438080,
    33996044154447652329621510792318226813960922690436,62719992576605234682,
    36944271200858972482959627925975033863863573413888,
    22207879508379695395460518259751313894660163755558,
    16495631009287779235186506015259550827901668275105]
private def orientationPart9 : Array ℕ := #[23417828102325201115109639890379552895209555002065,
    37811513011260717886475683604255606617107626896427,3563169,
    32054987755603834646982365456962303230044509569024,
    17318596063122234142964751901939342170867381120336,
    15421816420843383539544912469385570956424277983947,
    27233296959138266671963815269363350037125978720930,
    9467082948736122737045538647162684178949330,0,
    27165704310346373394486599099214855315515462033408,
    14690708534349171464824844287706141221407789579386,
    16655080825422576399764613585971269978656391563906,
    31048765815951332228817988081300729840272749980419,537831725245649056559407111545,
    37012812557568185333364893697565422602038760439808,
    22276420865088912141990832741402883591722679399977]
private def orientationPart10 : Array ℕ := #[13616894027500675880908969232166231697470739172260,
    20470549763828881014306117632930707345085234844243,
    34864234672764397785672160893238109643419454186410,30554593254594080,
    32123529112313051393512679938613764787913627795456,
    17387137419831450889495066383590911867929896764755,
    12543079439056280185271704240019643451349608504014,
    24286018620641946571160292558345853063437818599972,
    38679703529577463342526333705175489446566158392401,1735,
    27234245667055590141016913580866425012577977677824,
    12497853974573989636999300025778940144137114129533,
    13707802503267789175265895326494357962942103689720,
    28101487477455012128014465370283232866584577270402,
    4611960077262882323133211849227890136312,
    37081353914277398183770159469155811340213947465728]
private def orientationPart11 : Array ℕ := #[22344962221798128888521147223054453288785195044396,
    10738157045684369797338336476559879658606289478567,
    17523271425332560913502595375481861794960914686421,
    31916956334268077684868638182220612669731281476393,262008388890703993261411743,
    32192070469022268140042994420265226345782746021888,
    17455678776540667636025380865242481564992412409174,
    9664342457269176830998494501860293299352351617745,
    21338740282145626470356769847328356089749658479014,
    35732425191081143241722810994157992472877985682384,14884858463814,
    27302787023764806887547228062517994709640493322240,
    12566395331283206383529614507430509841199629773952,
    10760524181113001950767177067017445947150644969979,
    25154209138958692027210942659265735892896404560385,
    39547894047894208798576983806095372276024689888375]
private def orientationPart12 : Array ℕ := #[37149895270986611034175425240746200078389134491648,
    22413503578507345635051461704706022985847710688815,
    7677111886025745131033848149618538117406847138730,
    14575993086836240812699073118033016244836594528599,
    28969677995771757584065115471203115696043108766376,
    2246738798077736677767776748484314398,
    32260611825731484886573308901916687903651864248320,
    17524220133249884382555695346894051262054928053593,
    6785605475482064412413519189748285404087892396756,
    18391461943649306369553247136310859116061498358056,
    32785146852584823140919288283140495499189812972367,127638491547268509826501,
    27371328380474023634077542544169564406703008966656,
    12634936687992423130059928989082079538262145418371,
    7813245858958214726268458807099110483659164916222,
    22206930800462371926407419948248238919208231850368]
private def orientationPart13 : Array ℕ := #[36600615709397888697773461095077875302336517178358,
    37218436627695823884580691012336588816571572729452,
    22482044935216562381581776186357592682910226333234,
    7745653242734961877564162631270107814469362783149,
    11628714748339920711895550860584170694712253475112,
    26022399657275437483261592760185618722354936056359,
    19265871861465781153907827716744765305960938653,
    32329153182440701633103623383568149461520982474752,
    17592761489959101129086009828545620959117443698012,
    3906824099309087097527294746972964511054281663191,
    15444183605152986268749724425293362142373338237098,
    29837868514088503040115765572122998525501640262350,1094503889003640916109943798199620,
    27439869737183240380607857025821134103765524611072,
    12703478044701639876590243470733649235324661062790,
    4865967536803427499880346812559980348850700202497]
private def orientationPart14 : Array ℕ := #[19259652461966051825603897237230741945520059140351,
    33653337370901568596969938384060378328648344468341,
    37286977984405036734985956783989156851349126688235,
    22550586291925779128112090668009162379972741977653,
    7814194599444178624094477112921677511531878427568,
    8681436409843600611092028603135253791386253132075,
    23075121318779117382458070049168121748666763346342,
    37468806227714634153824111195997758131795048674332,
    32397694539149918379633937865219611019390104233618,
    17661302846668317875616324310197190656179959342431,
    2924911154186717371598710755109705787739095792346,
    12496905266656666167946201714275865168685178114133,
    26890590175592182939312242861105501551813467552333,
    9385375284354598714787835722372814754770115,
    26868680603336818589297748914275664177552969551872,
    12474995694401301817931707767446027794424684225646]
private def orientationPart15 : Array ℕ := #[1918689214757743493022283806664085569076473000440,
    16312374123469731724800374526213244971831886430334,
    30706059032405248496166415673042881354960171758324,
    37446896650764748186587699974617970846042250061162,
    23053211746523753032443576102338284374406265347645,
    8659526837588236261077534955508647991277980019655,
    6853655736328205133392828468016753456438600874321,
    21590047428809805637410435515601722528287333028183,
    36326439121291406141428049070689207396728196578268,
    33631427798646204246955177433382321323550426031713,
    19237742889710687475589403290400904571259561141654,
    4844057980775170704223362143571268188131275813664,
    11742939181585666385888588318326209384017570300074,
    26479330874067266889906201873413694252080115663405,
    19645164284041387057449206310951503969380658354,
    29815958941833138690101271625293161136055136550912]
private def orientationPart16 : Array ℕ := #[15422274032897621918735230478463524768112856935663,
    2924420058446036869672377567186289736606104582777,
    16632222626843127638384354676138181107432034748542,
    31368614319324728142401968231225665975872898298627,544953206567791345908514135432,
    26000490085020073133247098813355781348094438057662,
    11606805176084556361881057666526144964966152729672,
    6785114379619048154093266101875260666196605616594,
    21521506072100588890880121033950152831224817383764,
    36257897764582189394897734589037637699665680933849,
    36578706137140226906041899383568414004353787252318,
    22185021228207007576392926001418401544947733851671,
    7791336319271490805026884854588765161819448523681,
    11674397824876449639358273840145836441432152869163,
    26410789517358050143375887391762124555017600018986,
    19611696824710714817932451192957573453236851887]
private def orientationPart17 : Array ℕ := #[32763237280329458790904794205642393270659751870464,
    18369552371393942019538753189481021741801029645680,
    5803157040241119488045344001850820814480772334330,
    16563681270133910891854040194486611410369720615167,
    31300072962615511395871653749574096278810382654208,544024297969675887138487240069,
    28947768423516393234050621524373278321775178940416,
    14554083514580876462684580377543641938654325439689,
    6717119886972063824972204203039462252913116662355,
    21452964715391372144349806552298583134162301739345,
    36189356407872972648367420107386068002603165289430,
    39506216134100969507693355634362025390165539960411,
    25132299566703327677196448712435898518635906561688,
    10738614657767810905830407565606262135507621233698,
    11605856468167232924547717244134214000498791158188,
    26342248160648833396845572910110554857955084374567]
private def orientationPart18 : Array ℕ := #[19578229365380042578415696074963642937093045420,
    35710515618825777767374063890079736544637659119616,
    21316830709890262120342275900498518715489202355697,
    8681894022036202106418310436515351892355440085883,
    16495139913424694145323725712836880819188656763261,
    31231531605906294649341339267922526581747867009789,543095389371560428368460344706,
    31895046762012713334854144235326828246181213110272,
    17501361853077196563488103088561138912342498149706,
    9755708610342234685923940461205202052891553387220,
    21384423358682155397819492070647013437099786201516,
    36120815051163755901837105625734498305540649645011,15065331015256,
    28079577905199647777999971423453395492324075634688,
    13685892996264131006633930276623759109195793943715,
    11537315400270194564143165397562073040176773339693]
private def orientationPart19 : Array ℕ := #[26273706803939616650315258428458985160892568730148,
    19544761906049370338898940956969712420949238953,
    38657784283022871950273629232679118461579401625600,
    24264109048386582221145798611516015689177375065714,
    11560631003831284724791276871179882970230107837436,
    16426598556715477398810137939012751845391137235451,
    31162990249197077902811024786270956884685351365370,542166480773444969598433449343,
    34842325100509033435107437067061347286426859864064,
    20448640191573516664291625799578635886030670859723,
    12634445592129338040197148690792598397595122490197,
    21315882001972938651289177588995444708441309927978,
    36052273694454539155306791144082928608478134000592,15039548622421,
    31026856243695967878803494134470861171463970357248,
    16633171334760451107437452987641256082883966653732]
private def orientationPart20 : Array ℕ := #[13708260180573733735838742232531550295144870978222,
    26205165447230399903784943946807415463830053085785,
    19511294446718698099382185838975781904805432486,0,
    27211387386882902321949321322533512662865547773952,
    14439367985626367343164243305844414048104775588989,
    16358057200157921242555862989665159815613461549689,
    31094448892487861156280710304619387187622835720951,541237572175329510828406553980,
    37789603434270935598207294174127728562400502218752,
    23395918530069836765095148510596132859718843569740,
    15513182573916441394470356920379994742298691593174,
    21247340645263721904758871879439883206601467054760,
    35983732337745322408776476662431358911415618356173,15013766229586,
    33974134582192287979606747573796912675901063299072]
private def orientationPart21 : Array ℕ := #[19580449673256771208240975698658753056572139363749,
    16586997162360837090111950461897477571770528049967,
    26136624090521183157254629465155845767274767499991,
    19477826987388025859865430720981851388661626019,0,
    30158665725379222422752844033551009621238802808832,
    17318104967421449961537209740508945125979443340542,
    17660811750805232785753544007772069492416606356215,
    31025907535778644409750395822967817490560320076532,540308663577214052058379658617,0,
    26343196868566156865898671221613629833407016279757,
    18391919555703544748743565149967391087002260696151,
    21178799288554584406084550795539569024898940091174,
    35915190981036105662246162180779789214353102711754,14987983836751]
private def orientationPart22 : Array ℕ := #[36921412920686291158068228241520357680112826580992,
    22527728011753091309044498409676250030260312073766,
    19465734144147940444385158691263404848396185121712,
    26068082733811966410724314988082818164949998285653,
    19444359528057353620348675602987920872517819552,0,
    33105944063875542523556366612792896415582769905664,
    20196841949216532579910176175173476203854111092095,
    20539548732592336140026752237137996769042263421813,
    30957366179069427663220081341316247793498068888452,539379754979098593288352763254,0,
    29290475207062476966702193932631126807087694217216,
    21270656537490648103016773379554787431705829799128,
    21110972133204233957535829121766366401681615039396,
    35846649624326888915715847699128219517290587067335]
private def orientationPart23 : Array ℕ := #[14962201443916,
    39848755580350399879147344267029904207806285742080,
    25475006350249411409848021120693747003948484783783,
    22344471125935043798658366920629332125021842193457,
    25999541377102749705425782435666148188702484898771,
    19410892068726681380831920484993990356374013085,0,
    36053222402371861490513612253635287224874828824576,
    23075578931011615198283142609838007281728778843648,
    23418285714379439494299960466503924045667920487411,
    30888824822360210916689766859667057898283929181186,538450846380983134518325867891,0,
    32237753545558797067505716643584136035526804242432,
    24149393519277751457289981609142183776409398902105,
    24492100302823835189941554012378515966313998916642]
private def orientationPart24 : Array ℕ :=
    #[35778108267617672169185533217476649820228071560241,14936419051081,0,
    28422284688745731510651543831711243977636653826048,
    25223208107722147152931575149995259401647499265202,
    25931000390913375717033228802094634213174482736209,
    19377424609396009141315165367000059840230206618,0,
    39000490984861291301401179383234042157022555668480,
    25954315912806697816656109044502538359603446595201,
    26297022696166542848573168695869851322293577553009,
    30820283465650994170180823628832965522369557040256,537521937782867675748298972528,0,
    35185031884055117167754364932328618477889303609344,
    27028130501064854811563189838729580121112968005082]
private def orientationPart25 : Array ℕ := #[27370837284610938544214762241744443242939655982240,
    35709566910908455422655218735825081355581297886383,14910636658246,0,
    31369563027242051611455066542728709392764845948928,
    28101945089509250507204783379361186678273156336947,
    28444651873055334239856355787619035163585734411471,
    19343957150065336901798410249006129324086400222,0,0,
    28833052894601780435029075479167069437478114344960,
    29175759677953646202846376925235778598919234618607,
    30751742109133334334420695162987815204986800307454,536593029184752216978272077165,0,
    38132310217777123010360075555892558041468027011072]
private def orientationPart26 : Array ℕ := #[29906867482851958165836398068316976465816537108059,
    30249574266398041898487970471110370519565313047838,
    35641025554199238676124915294112776707549015143725,14884854265411,0,
    34316841365738371712258317714211504043394378760192,
    30980682071296353861477991608727113954898813408692,
    31323388854842437594129564016984962440211391477069,
    19310489690734664662281655131012199444084616540,0,0,
    31711789876396863053402041913831600499908952457216,
    32054496659740749557119585154601705875544891684205,
    32397203443286833289771157562859554360857469906300,535664120586636758208245181802,0]
private def orientationPart27 : Array ℕ := #[0,32785604464639061520109606297904372810520106211036,
    33128311248185145252761178700476297796190970113436,
    35572484197490120658075835492675110202463868511659,14859071872576,0,
    37264119704232355410094557099472301370988761710592,
    33859419053083457215751199838093041231524470480437,
    34202125836629540948402772246350889716837048542667,
    19277022231403992422764905698905703926335462874,0,0,
    34590526858191945671775008215613176058178766372864,
    34933233641527852911392793383967633152170548749803,
    35275940425073936644044365792225481637483126971898,534735211988521299438545688073]
private def orientationPart28 : Array ℕ := #[0,0,35664341446426164874382814527491769155216117596160,
    36007048229972248607034386929842225072816627179034,
    35504824379436404090099454044185972437390619399721,14833289479741,0,
    40191295026599830250601332899697783040538144931840,
    36738156034870560570024408067458968508150127552182,
    37080862818416644302675980475716816993462705608265,
    19243554772073370927054123410763958911042244184,0,0,
    37469263839987027146789673536507648506971472003072,
    37811970623314956265666001613333560428796205815401,
    38154677406861039998317574021591408914108784037496]
private def orientationPart29 : Array ℕ := #[533806303393326338483818874503,0,0,
    38543078428213268228656022757014137058703699869696,
    38885785211759351961307595159208152349442284244632,
    39228491995305435693959167567466000834754862466727,14807507254966,0,0,
    39616893016657663924297616296824895784775780925440,
    39959599800203747656949188705082744270088362673863,
    19210539540249828837296429373452734723427581654,0,0,0,0]
private def orientationPart30 : Array ℕ := #[0,0]
private def orientation (i : ℕ) :=
  let w := i/15
  let p := (if w < 240 then
    (if w < 112 then
     (if w < 48 then
      (if w < 16 then
       orientationPart0.getD (w%16) 0 else
       (if w < 32 then
        orientationPart1.getD (w%16) 0 else
        orientationPart2.getD (w%16) 0)) else
      (if w < 80 then
       (if w < 64 then
        orientationPart3.getD (w%16) 0 else
        orientationPart4.getD (w%16) 0) else
       (if w < 96 then
        orientationPart5.getD (w%16) 0 else
        orientationPart6.getD (w%16) 0))) else
     (if w < 176 then
      (if w < 144 then
       (if w < 128 then
        orientationPart7.getD (w%16) 0 else
        orientationPart8.getD (w%16) 0) else
       (if w < 160 then
        orientationPart9.getD (w%16) 0 else
        orientationPart10.getD (w%16) 0)) else
      (if w < 208 then
       (if w < 192 then
        orientationPart11.getD (w%16) 0 else
        orientationPart12.getD (w%16) 0) else
       (if w < 224 then
        orientationPart13.getD (w%16) 0 else
        orientationPart14.getD (w%16) 0)))) else
    (if w < 368 then
     (if w < 304 then
      (if w < 272 then
       (if w < 256 then
        orientationPart15.getD (w%16) 0 else
        orientationPart16.getD (w%16) 0) else
       (if w < 288 then
        orientationPart17.getD (w%16) 0 else
        orientationPart18.getD (w%16) 0)) else
      (if w < 336 then
       (if w < 320 then
        orientationPart19.getD (w%16) 0 else
        orientationPart20.getD (w%16) 0) else
       (if w < 352 then
        orientationPart21.getD (w%16) 0 else
        orientationPart22.getD (w%16) 0))) else
     (if w < 432 then
      (if w < 400 then
       (if w < 384 then
        orientationPart23.getD (w%16) 0 else
        orientationPart24.getD (w%16) 0) else
       (if w < 416 then
        orientationPart25.getD (w%16) 0 else
        orientationPart26.getD (w%16) 0)) else
      (if w < 464 then
       (if w < 448 then
        orientationPart27.getD (w%16) 0 else
        orientationPart28.getD (w%16) 0) else
       (if w < 480 then
        orientationPart29.getD (w%16) 0 else
        orientationPart30.getD (w%16) 0)))))
  (p >>> (11*(i%15))) % 2048
private def widthPart0 : Array ℕ := #[22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118905733301617262559824259812471248783361,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072250112946577679619367824781215745,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438614783329658495268030465,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550667699540662986757,
    22847118903072248843438160550523232354171881473]
private def widthPart1 : Array ℕ := #[320049177386479217125761755040076540685829801985,
    22847118903072248843438160550523232397247410185,
    22847118903072248843438160550523232354171881473,
    891015325585588604803598650523974937763351889921,
    22847118903072248843438160550523232354171893803,
    22847118903072248843438160550523232354171881473,
    183323417592265578188387462885373150217396815873,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847162650709731709839365509832475505764337665,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903083988568347549343050061423076104202,
    22847118903072248843438160550523232354171881473,
    2353341948830296666353499481337032143896557127681,
    22847118903072248846549640908488350034477377633]
private def widthPart2 : Array ℕ := #[22847118903072248843438160550523232354171881473,
    2489432399013167342909322520748960575383895279617,
    22847118903072248843438161366936846253775087634,
    22847118903072248843438160550523232354171881473,
    2947256026862091027351036833293262098809564956673,
    22847118903072248843438160550523444801046861957,
    22847118903072248843438160550523232354171881473,
    3723132533958837594974348529869412422446636599297,
    22847118903072248843438160550523232354226780246,
    22847118903072248843438160550523232354171881473,
    4820607478208426215013349749573562641025681758223,
    22847118903072248843438160550523232354171881487,
    2605987118407039449599034710717834025939266177025,
    23015681477036148385453225941874744244320706777,
    22847118903072248843438160550523232354171881473,
    5232079529865471441441160544223848576804487956481]
private def widthPart3 : Array ℕ := #[22847118945960784498032258762940268689404385503,
    22847118903072248843438160550523232354171881473,
    2788741867552516893406732775752663482595578742785,
    22847118903072259713192594069483439525579706395,
    22847118903072248843438160550523232354171881473,
    6237241148904494860806131964085936583032428300289,
    22847118903072248843440905880514137272906995989,
    22847118903072248843438160550523232354171881473,
    3611528046877432122945827038915691715331376277524,
    22847118903072248843438160551214466084467023937,
    9207587543769855049370364325166806483650081720321,
    8521840151716796088684052659458222394120482826369,
    22847118903072248843438160550523232527733004417,
    9113848572390205591145602482300165681511315539969,
    5074346136223113164284335448314383436311532656834,
    22847118903072248843438160550523232354171924943]
private def widthPart4 : Array ℕ := #[9344560932418476405755262739424879285087433132033,
    530883042551227963195335900708989097319905130899,
    22847118903072248843438160550523232354171881473,
    9890403596787123696972751286919067654029341362177,
    22847245594795080550657987943300630568051247140,
    22847118903072248843438160550523232354171881473,
    10760970691712306863605326944449694100198572345369,
    22847118903103783098736136086493604848289646687,
    7177751442276988554079718789342048565555695192065,
    11946088271518013288576792450027555170129017385567,
    22847118903072248851273534136062738378523736330,
    14142565130060976538002615334001815737176260872193,
    13456816365542162710663220482802538704391860545737,
    22847118903072248843438162494288760904690653385,
    3563426701592165642710105206596305925633587808257,
    15280894820058596341084855950335024257667336598117]
private def widthPart5 : Array ℕ := #[22847118903072248843438160550523713838718003372,
    14690786755737382635119792345603423723619279177729,
    17432106186017585389607748678194538092350842063485,
    22847118903072248843438160550523232354290985747,
    7726127247660853552810038736594126787159726438430,
    19894830790198792340809158932245825680487888883757,
    20631255829888338114087897843062230095978993551390,
    16518444655287006840353304211821391145349127252845,
    23186695881734949439055610891822067460559268567,
    20303718568798115513835148356533910295550137206785,
    4484514707463832890415959239958013171179233905074,
    22847118986772379362701274812966780555039118105,
    20311286253877267016479944139048029419945966176257,
    19616952388466270474702646113730879131549479655715,
    22847118903072269452819003842212425697037371683,
    20625986604973673219721196116315010211803291453441]
private def widthPart6 : Array ℕ := #[10834629994362265800946196717403902154559727573438,
    22847118903072248843443230178170927230133171143,
    3047658459351482042790239750732800022177531639843,
    24002241801468828553825107314690759243069086550201,
    14035341958438201054842274451424185921496833747159,
    22222114552632519388073578549813121467316261429647,
    6680824811044370598512801018994893124337594689590,
    27622479276816181105568974366078910053672771858831,
    23509663039627114986445381340281500245725722983583,
    36970223250780257630578741923984468207508421641,
    13760934691593950946470312071824076227095943972865,
    25102817451612680379139184678245986532924840883359,
    22847118903072249037051603959288864408890178090,
    27713751599073576821324176959074198725263787821057,
    2091131836988722132366134355404391483229486635407,
    22847118903072248843438160550523235932746148239]
private def widthPart7 : Array ℕ := #[14126553721323320585021011394566093252416164071425,
    26366282670727672275994402685486393159252754677,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160550523232354171881473,
    22847118903072248843438160596157901547573312755,309636199371819590008965121]
private def width (i : ℕ) :=
  let w := i/15
  let p := (if w < 64 then
    (if w < 32 then
     (if w < 16 then
      widthPart0.getD (w%16) 0 else
      widthPart1.getD (w%16) 0) else
     (if w < 48 then
      widthPart2.getD (w%16) 0 else
      widthPart3.getD (w%16) 0)) else
    (if w < 96 then
     (if w < 80 then
      widthPart4.getD (w%16) 0 else
      widthPart5.getD (w%16) 0) else
     (if w < 112 then
      widthPart6.getD (w%16) 0 else
      widthPart7.getD (w%16) 0)))
  (p >>> (11*(i%15))) % 2048
private def heightPart0 : Array ℕ := #[5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291562746538392559682,
    5938800304074780122207010426743625626645608796225,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291562746538442891332,
    5938800304074863188815580867786074570746841272385,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291562746882007244870,
    5938800304585203662447290691365307662086816665665,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939291564716931999342664,
    5938803091670588394526589007332900326212129525825,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766939301939321627862114378]
private def heightPart1 : Array ℕ := #[5953072781001839710876543227117196038570173009985,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112065766991238783853174694092876,
    76090878895958120185842871023430513698824698204225,
    5938800304074780112065766939291562746538392555585,
    5938800304074780112066018400585562301712975536206,
    6121577908622966096298548849442677728673293144129,
    5938800304074780112065766939291562746538392556481,
    5938800304074780113254208733986895985015496384592,
    5938800304074780112066076424301384091607117336641,
    5938800304074780112065766939291562746538396749889,
    5938800304074785628962902541564996725260380020818,
    5938800304074780112066115109927611759740707934273,
    5938800304074780112065766939291562746557719908417,
    5938800304100035768746889603993986818435155501140,
    6121488706152512447437769901401275562834425811009]
private def heightPart2 : Array ℕ := #[5938800304074780112065766939291562834499356332231,
    5938800418410984950094676748073829054355498868822,
    5938800304074780112066192481180067096007889129537,
    5938800304074780112065766939291959063305601159233,
    5939313226832994677730722360148617208745759088728,
    5938889507055657311308533866921441845528771170369,
    5938800304074780112065766941062450177889387417921,
    8222418918595361875710771152671008623702713835610,
    6121490796336951259302397782058484716871436472385,
    5938800304074780112065774797311696093433469079745,
    6030211064602486566183189323427168311388703826012,
    5938800304074780112066308538058750100408660922460,
    5938800304074780112100429260391553394235568033857,
    17727977755178625111569812597170823530832731054174,
    5938800304074780112066347223684977768542251638850,
    5938800304074780264183838966679090926142777200705]
private def heightPart3 : Array ℕ := #[6030300267072857139244853607519004135519687024736,
    6135761182569148495867177179658074611852664643652,
    5938800304075444726222116326721761799125315358913,
    6030166462599007579534878691425806946120296046690,
    5938889507566080861690134990247642099612135989314,
    5938800306967180231210772585961135196325879746887,
    52798441864812691019064400131558940754115245645889,
    5938800304074780112065766939291562746609309868100,
    5938800304074780112065766939291562746538392555585,
    6030166462599381343779054784408379446066977968193,
    76273567297522770504700072686753879087741460029506,
    5938800304074780112224223925453704875281150644417,
    6036009257864948626072771865405134957482734784577,
    5938800304074780112065766939291562746538392555588,
    5938800304074780112065766939291562746538392555585]
private def height (i : ℕ) :=
  let w := i/28
  let p := (if w < 32 then
    (if w < 16 then
     heightPart0.getD (w%16) 0 else
     heightPart1.getD (w%16) 0) else
    (if w < 48 then
     heightPart2.getD (w%16) 0 else
     heightPart3.getD (w%16) 0))
  (p >>> (6*(i%28))) % 64
private def shearPart0 : Array ℕ := #[0,0,0,0,0,1298074214633706907132624082305024,0,0,
    619574482552497452036915200,0,0,
    221433144808226947072,0,0,70463262851072,0]
private def shearPart1 : Array ℕ := #[182966463981344497564729800567943481975816323072,20979715,0,
    502681152007839510120354901105282506185152397312,6,0,
    78085323159500756540512020952540672730071040,0,0,
    21315680495999662659262793099629297664,0,0,5706911894094106786820381640704,0,
    1051569339091513003615975259428460838453000536064,1515290606639133445199933]
private def shearPart2 : Array ℕ := #[0,1438844227344258181495763024955246448431717154816,
    396492766412105734,0,
    1805234277024597534415819147045016883976313241600,103410761830,0,
    1324976649588319117645860222250208390940612100096,26636,0,
    320885488123490474502663737356853550309678915584,0,
    2240433215997779788602815168402481314517569503232,
    81705179865621544402315215202928333758531,0,
    3060633189654884505971704271788163969117266640896]
private def shearPart3 : Array ℕ := #[20856048452809682735948812840652983,0,
    594493396436779184385416339490452682480340172800,5263664128075650497868132361,0,
    3930484193208320382378059802092393512249057083392,1334366291801024196768,0,
    2512469096219746551529470223540544214607711651840,334406665404431,
    4366129097949119521142429066292186809086869766144,
    6488669783830431225930897949941501194247778517100,84318226,
    5367477894395717759713366782967363901380173496320,
    459964630311714289024738358982767957017018603642,21]
private def shearPart4 : Array ℕ := #[8109389149055999696090340062831664393165345914880,
    246691538204672185966137101220848307880372311,0,
    5345020798530719494137273742648832768451941498880,
    61173058755364187204070527707090661388,0,
    6878430900558671982587199756971113657183983763456,15305019644998584761784681916471,
    6583726350863603951648311659183476201422315323392,
    1371921575242497670493395727742255837621204038028,3779671642557692431157452,
    8363215360195320357770971593238750095366391070720,
    1990776472546456833546409572581769145460351543383,942941378831704175,
    1462205243961076282177112007737751059611066040320,
    9272694569608959663502190882502683091246808260673]
private def shearPart5 : Array ℕ := #[232038271000,
    10625225483870916675155054134066965521623815290880,
    6012125611863070820745417818528740765138668069127,57751,
    1010580799248161524252794801754162896938611656704,
    662555287413952460759469504009100471509285675023,
    9966515239656114910676293996102369834083731636224,
    10649074399076506393326507226487587508390202687770,
    164575147809854520235223809589494080444697,
    12036741362057634994977490136932186745093220204544,
    1645539452717844353982041903475510127891117994118,40259415071079388249652519156461642,
    2447730545326096680044632753666962998065159471104,
    5937596120062553102294456077324128931643353378999,9983462774277688753768654953,
    1807031615982763368545188247399072017453991067648]
private def shearPart6 : Array ℕ := #[8272417855661908167614502061274057887325239282030,
    2436135790370548445326,
    1121353092599869224209811304868888577804568109056,
    4110789017550822525657103608943269554901790996530,
    13212845868578816986701219272910928745945604085790,
    11715429910481502728798285561709139713599654592875,
    740998176921511622747996898186221691792660518930,
    16399568837838173708425139894514122133390504300577,
    15242414688761163029118419485886380590262954264767,
    9549816317628259774630153560724951926229459139,
    10103208724476011029285358602397336871959749722112,
    21789345910165729069633669661330005851251560829581,132513241964184724852472725824,
    4967714686433933323620438944578357591516911763456,
    598419488736980202060898824081434872751168004186,2474431682866]
private def shearPart7 : Array ℕ := #[11967082141194143424390169196851667511805783048192,
    2459370634673901477339094548373937120318963862,0,0,17805272901375161092,0]
private def shear (i : ℕ) :=
  let w := i/15
  let p := (if w < 64 then
    (if w < 32 then
     (if w < 16 then
      shearPart0.getD (w%16) 0 else
      shearPart1.getD (w%16) 0) else
     (if w < 48 then
      shearPart2.getD (w%16) 0 else
      shearPart3.getD (w%16) 0)) else
    (if w < 96 then
     (if w < 80 then
      shearPart4.getD (w%16) 0 else
      shearPart5.getD (w%16) 0) else
     (if w < 112 then
      shearPart6.getD (w%16) 0 else
      shearPart7.getD (w%16) 0)))
  (p >>> (11*(i%15))) % 2048
private def normal (i : G) : U := Fin.ofNat 1764 (orientation i.val)
private def box (u : U) : Rect := ⟨width u.val,height u.val,shear u.val⟩
private def okU (u : U) := (lead u).im ≤ (lead u).re ∧ 0 < n (lead u) ∧ n (lead u) ≤ 1267
private instance uDec (u : U) : Decidable (okU u) := by unfold okU; infer_instance
private def leadMem (k : S) (u : U) := (stageWord k).testBit (85*(u.val%42+42)+(u.val/42+42))
private def link (j : ℕ) :=
  let i := Fin.ofNat 7225 j
  let z := atGrid i
  let u := normal i
  let w := lead u
  (∀ k : K, which (up k) i = (which (down k) i ||
    decide (0 < n z ∧ (n z).natAbs ≤ sizeBefore k) && leadMem (up k) u)) ∧
    (0 < n z → (n z).natAbs ≤ 1267 → okU u ∧ n w = n z ∧
      residue z w = residue z 0 ∧ residue w z = residue w 0)
private instance linkDec (j : ℕ) : Decidable (link j) := by unfold link; infer_instance
private lemma allLinksAt0 : ∀ u : Fin 120, link (0 + u.val) := by decide +kernel
private lemma allLinksAt120 : ∀ u : Fin 120, link (120 + u.val) := by decide +kernel
private lemma allLinksAt240 : ∀ u : Fin 120, link (240 + u.val) := by decide +kernel
private lemma allLinksAt360 : ∀ u : Fin 120, link (360 + u.val) := by decide +kernel
private lemma allLinksAt480 : ∀ u : Fin 120, link (480 + u.val) := by decide +kernel
private lemma allLinksAt600 : ∀ u : Fin 120, link (600 + u.val) := by decide +kernel
private lemma allLinksAt720 : ∀ u : Fin 120, link (720 + u.val) := by decide +kernel
private lemma allLinksAt840 : ∀ u : Fin 120, link (840 + u.val) := by decide +kernel
private lemma allLinksAt960 : ∀ u : Fin 120, link (960 + u.val) := by decide +kernel
private lemma allLinksAt1080 : ∀ u : Fin 120, link (1080 + u.val) := by decide +kernel
private lemma allLinksAt1200 : ∀ u : Fin 120, link (1200 + u.val) := by decide +kernel
private lemma allLinksAt1320 : ∀ u : Fin 120, link (1320 + u.val) := by decide +kernel
private lemma allLinksAt1440 : ∀ u : Fin 120, link (1440 + u.val) := by decide +kernel
private lemma allLinksAt1560 : ∀ u : Fin 120, link (1560 + u.val) := by decide +kernel
private lemma allLinksAt1680 : ∀ u : Fin 120, link (1680 + u.val) := by decide +kernel
private lemma allLinksAt1800 : ∀ u : Fin 120, link (1800 + u.val) := by decide +kernel
private lemma allLinksAt1920 : ∀ u : Fin 120, link (1920 + u.val) := by decide +kernel
private lemma allLinksAt2040 : ∀ u : Fin 120, link (2040 + u.val) := by decide +kernel
private lemma allLinksAt2160 : ∀ u : Fin 120, link (2160 + u.val) := by decide +kernel
private lemma allLinksAt2280 : ∀ u : Fin 120, link (2280 + u.val) := by decide +kernel
private lemma allLinksAt2400 : ∀ u : Fin 120, link (2400 + u.val) := by decide +kernel
private lemma allLinksAt2520 : ∀ u : Fin 120, link (2520 + u.val) := by decide +kernel
private lemma allLinksAt2640 : ∀ u : Fin 120, link (2640 + u.val) := by decide +kernel
private lemma allLinksAt2760 : ∀ u : Fin 120, link (2760 + u.val) := by decide +kernel
private lemma allLinksAt2880 : ∀ u : Fin 120, link (2880 + u.val) := by decide +kernel
private lemma allLinksAt3000 : ∀ u : Fin 120, link (3000 + u.val) := by decide +kernel
private lemma allLinksAt3120 : ∀ u : Fin 120, link (3120 + u.val) := by decide +kernel
private lemma allLinksAt3240 : ∀ u : Fin 120, link (3240 + u.val) := by decide +kernel
private lemma allLinksAt3360 : ∀ u : Fin 120, link (3360 + u.val) := by decide +kernel
private lemma allLinksAt3480 : ∀ u : Fin 120, link (3480 + u.val) := by decide +kernel
private lemma allLinksAt3600 : ∀ u : Fin 120, link (3600 + u.val) := by decide +kernel
private lemma allLinksAt3720 : ∀ u : Fin 120, link (3720 + u.val) := by decide +kernel
private lemma allLinksAt3840 : ∀ u : Fin 120, link (3840 + u.val) := by decide +kernel
private lemma allLinksAt3960 : ∀ u : Fin 120, link (3960 + u.val) := by decide +kernel
private lemma allLinksAt4080 : ∀ u : Fin 120, link (4080 + u.val) := by decide +kernel
private lemma allLinksAt4200 : ∀ u : Fin 120, link (4200 + u.val) := by decide +kernel
private lemma allLinksAt4320 : ∀ u : Fin 120, link (4320 + u.val) := by decide +kernel
private lemma allLinksAt4440 : ∀ u : Fin 120, link (4440 + u.val) := by decide +kernel
private lemma allLinksAt4560 : ∀ u : Fin 120, link (4560 + u.val) := by decide +kernel
private lemma allLinksAt4680 : ∀ u : Fin 120, link (4680 + u.val) := by decide +kernel
private lemma allLinksAt4800 : ∀ u : Fin 120, link (4800 + u.val) := by decide +kernel
private lemma allLinksAt4920 : ∀ u : Fin 120, link (4920 + u.val) := by decide +kernel
private lemma allLinksAt5040 : ∀ u : Fin 120, link (5040 + u.val) := by decide +kernel
private lemma allLinksAt5160 : ∀ u : Fin 120, link (5160 + u.val) := by decide +kernel
private lemma allLinksAt5280 : ∀ u : Fin 120, link (5280 + u.val) := by decide +kernel
private lemma allLinksAt5400 : ∀ u : Fin 120, link (5400 + u.val) := by decide +kernel
private lemma allLinksAt5520 : ∀ u : Fin 120, link (5520 + u.val) := by decide +kernel
private lemma allLinksAt5640 : ∀ u : Fin 120, link (5640 + u.val) := by decide +kernel
private lemma allLinksAt5760 : ∀ u : Fin 120, link (5760 + u.val) := by decide +kernel
private lemma allLinksAt5880 : ∀ u : Fin 120, link (5880 + u.val) := by decide +kernel
private lemma allLinksAt6000 : ∀ u : Fin 120, link (6000 + u.val) := by decide +kernel
private lemma allLinksAt6120 : ∀ u : Fin 120, link (6120 + u.val) := by decide +kernel
private lemma allLinksAt6240 : ∀ u : Fin 120, link (6240 + u.val) := by decide +kernel
private lemma allLinksAt6360 : ∀ u : Fin 120, link (6360 + u.val) := by decide +kernel
private lemma allLinksAt6480 : ∀ u : Fin 120, link (6480 + u.val) := by decide +kernel
private lemma allLinksAt6600 : ∀ u : Fin 120, link (6600 + u.val) := by decide +kernel
private lemma allLinksAt6720 : ∀ u : Fin 120, link (6720 + u.val) := by decide +kernel
private lemma allLinksAt6840 : ∀ u : Fin 120, link (6840 + u.val) := by decide +kernel
private lemma allLinksAt6960 : ∀ u : Fin 120, link (6960 + u.val) := by decide +kernel
private lemma allLinksAt7080 : ∀ u : Fin 120, link (7080 + u.val) := by decide +kernel
private lemma allLinksAt7200 : ∀ u : Fin 25, link (7200 + u.val) := by decide +kernel
private lemma allLinksFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 1440) : link n := by
  by_cases h0 : n < 120
  · exact (show 0 + (n-0) = n by omega) ▸ allLinksAt0 ⟨n - 0, by omega⟩
  by_cases h120 : n < 240
  · exact (show 120 + (n-120) = n by omega) ▸ allLinksAt120 ⟨n - 120, by omega⟩
  by_cases h240 : n < 360
  · exact (show 240 + (n-240) = n by omega) ▸ allLinksAt240 ⟨n - 240, by omega⟩
  by_cases h360 : n < 480
  · exact (show 360 + (n-360) = n by omega) ▸ allLinksAt360 ⟨n - 360, by omega⟩
  by_cases h480 : n < 600
  · exact (show 480 + (n-480) = n by omega) ▸ allLinksAt480 ⟨n - 480, by omega⟩
  by_cases h600 : n < 720
  · exact (show 600 + (n-600) = n by omega) ▸ allLinksAt600 ⟨n - 600, by omega⟩
  by_cases h720 : n < 840
  · exact (show 720 + (n-720) = n by omega) ▸ allLinksAt720 ⟨n - 720, by omega⟩
  by_cases h840 : n < 960
  · exact (show 840 + (n-840) = n by omega) ▸ allLinksAt840 ⟨n - 840, by omega⟩
  by_cases h960 : n < 1080
  · exact (show 960 + (n-960) = n by omega) ▸ allLinksAt960 ⟨n - 960, by omega⟩
  by_cases h1080 : n < 1200
  · exact (show 1080 + (n-1080) = n by omega) ▸ allLinksAt1080 ⟨n - 1080, by omega⟩
  by_cases h1200 : n < 1320
  · exact (show 1200 + (n-1200) = n by omega) ▸ allLinksAt1200 ⟨n - 1200, by omega⟩
  exact (show 1320 + (n-1320) = n by omega) ▸ allLinksAt1320 ⟨n - 1320, by omega⟩
private lemma allLinksFrom1440 (n : ℕ) (lo : 1440 ≤ n) (hi : n < 2880) : link n := by
  by_cases h1440 : n < 1560
  · exact (show 1440 + (n-1440) = n by omega) ▸ allLinksAt1440 ⟨n - 1440, by omega⟩
  by_cases h1560 : n < 1680
  · exact (show 1560 + (n-1560) = n by omega) ▸ allLinksAt1560 ⟨n - 1560, by omega⟩
  by_cases h1680 : n < 1800
  · exact (show 1680 + (n-1680) = n by omega) ▸ allLinksAt1680 ⟨n - 1680, by omega⟩
  by_cases h1800 : n < 1920
  · exact (show 1800 + (n-1800) = n by omega) ▸ allLinksAt1800 ⟨n - 1800, by omega⟩
  by_cases h1920 : n < 2040
  · exact (show 1920 + (n-1920) = n by omega) ▸ allLinksAt1920 ⟨n - 1920, by omega⟩
  by_cases h2040 : n < 2160
  · exact (show 2040 + (n-2040) = n by omega) ▸ allLinksAt2040 ⟨n - 2040, by omega⟩
  by_cases h2160 : n < 2280
  · exact (show 2160 + (n-2160) = n by omega) ▸ allLinksAt2160 ⟨n - 2160, by omega⟩
  by_cases h2280 : n < 2400
  · exact (show 2280 + (n-2280) = n by omega) ▸ allLinksAt2280 ⟨n - 2280, by omega⟩
  by_cases h2400 : n < 2520
  · exact (show 2400 + (n-2400) = n by omega) ▸ allLinksAt2400 ⟨n - 2400, by omega⟩
  by_cases h2520 : n < 2640
  · exact (show 2520 + (n-2520) = n by omega) ▸ allLinksAt2520 ⟨n - 2520, by omega⟩
  by_cases h2640 : n < 2760
  · exact (show 2640 + (n-2640) = n by omega) ▸ allLinksAt2640 ⟨n - 2640, by omega⟩
  exact (show 2760 + (n-2760) = n by omega) ▸ allLinksAt2760 ⟨n - 2760, by omega⟩
private lemma allLinksFrom2880 (n : ℕ) (lo : 2880 ≤ n) (hi : n < 4320) : link n := by
  by_cases h2880 : n < 3000
  · exact (show 2880 + (n-2880) = n by omega) ▸ allLinksAt2880 ⟨n - 2880, by omega⟩
  by_cases h3000 : n < 3120
  · exact (show 3000 + (n-3000) = n by omega) ▸ allLinksAt3000 ⟨n - 3000, by omega⟩
  by_cases h3120 : n < 3240
  · exact (show 3120 + (n-3120) = n by omega) ▸ allLinksAt3120 ⟨n - 3120, by omega⟩
  by_cases h3240 : n < 3360
  · exact (show 3240 + (n-3240) = n by omega) ▸ allLinksAt3240 ⟨n - 3240, by omega⟩
  by_cases h3360 : n < 3480
  · exact (show 3360 + (n-3360) = n by omega) ▸ allLinksAt3360 ⟨n - 3360, by omega⟩
  by_cases h3480 : n < 3600
  · exact (show 3480 + (n-3480) = n by omega) ▸ allLinksAt3480 ⟨n - 3480, by omega⟩
  by_cases h3600 : n < 3720
  · exact (show 3600 + (n-3600) = n by omega) ▸ allLinksAt3600 ⟨n - 3600, by omega⟩
  by_cases h3720 : n < 3840
  · exact (show 3720 + (n-3720) = n by omega) ▸ allLinksAt3720 ⟨n - 3720, by omega⟩
  by_cases h3840 : n < 3960
  · exact (show 3840 + (n-3840) = n by omega) ▸ allLinksAt3840 ⟨n - 3840, by omega⟩
  by_cases h3960 : n < 4080
  · exact (show 3960 + (n-3960) = n by omega) ▸ allLinksAt3960 ⟨n - 3960, by omega⟩
  by_cases h4080 : n < 4200
  · exact (show 4080 + (n-4080) = n by omega) ▸ allLinksAt4080 ⟨n - 4080, by omega⟩
  exact (show 4200 + (n-4200) = n by omega) ▸ allLinksAt4200 ⟨n - 4200, by omega⟩
private lemma allLinksFrom4320 (n : ℕ) (lo : 4320 ≤ n) (hi : n < 5760) : link n := by
  by_cases h4320 : n < 4440
  · exact (show 4320 + (n-4320) = n by omega) ▸ allLinksAt4320 ⟨n - 4320, by omega⟩
  by_cases h4440 : n < 4560
  · exact (show 4440 + (n-4440) = n by omega) ▸ allLinksAt4440 ⟨n - 4440, by omega⟩
  by_cases h4560 : n < 4680
  · exact (show 4560 + (n-4560) = n by omega) ▸ allLinksAt4560 ⟨n - 4560, by omega⟩
  by_cases h4680 : n < 4800
  · exact (show 4680 + (n-4680) = n by omega) ▸ allLinksAt4680 ⟨n - 4680, by omega⟩
  by_cases h4800 : n < 4920
  · exact (show 4800 + (n-4800) = n by omega) ▸ allLinksAt4800 ⟨n - 4800, by omega⟩
  by_cases h4920 : n < 5040
  · exact (show 4920 + (n-4920) = n by omega) ▸ allLinksAt4920 ⟨n - 4920, by omega⟩
  by_cases h5040 : n < 5160
  · exact (show 5040 + (n-5040) = n by omega) ▸ allLinksAt5040 ⟨n - 5040, by omega⟩
  by_cases h5160 : n < 5280
  · exact (show 5160 + (n-5160) = n by omega) ▸ allLinksAt5160 ⟨n - 5160, by omega⟩
  by_cases h5280 : n < 5400
  · exact (show 5280 + (n-5280) = n by omega) ▸ allLinksAt5280 ⟨n - 5280, by omega⟩
  by_cases h5400 : n < 5520
  · exact (show 5400 + (n-5400) = n by omega) ▸ allLinksAt5400 ⟨n - 5400, by omega⟩
  by_cases h5520 : n < 5640
  · exact (show 5520 + (n-5520) = n by omega) ▸ allLinksAt5520 ⟨n - 5520, by omega⟩
  exact (show 5640 + (n-5640) = n by omega) ▸ allLinksAt5640 ⟨n - 5640, by omega⟩
private lemma allLinksFrom5760 (n : ℕ) (lo : 5760 ≤ n) (hi : n < 7200) : link n := by
  by_cases h5760 : n < 5880
  · exact (show 5760 + (n-5760) = n by omega) ▸ allLinksAt5760 ⟨n - 5760, by omega⟩
  by_cases h5880 : n < 6000
  · exact (show 5880 + (n-5880) = n by omega) ▸ allLinksAt5880 ⟨n - 5880, by omega⟩
  by_cases h6000 : n < 6120
  · exact (show 6000 + (n-6000) = n by omega) ▸ allLinksAt6000 ⟨n - 6000, by omega⟩
  by_cases h6120 : n < 6240
  · exact (show 6120 + (n-6120) = n by omega) ▸ allLinksAt6120 ⟨n - 6120, by omega⟩
  by_cases h6240 : n < 6360
  · exact (show 6240 + (n-6240) = n by omega) ▸ allLinksAt6240 ⟨n - 6240, by omega⟩
  by_cases h6360 : n < 6480
  · exact (show 6360 + (n-6360) = n by omega) ▸ allLinksAt6360 ⟨n - 6360, by omega⟩
  by_cases h6480 : n < 6600
  · exact (show 6480 + (n-6480) = n by omega) ▸ allLinksAt6480 ⟨n - 6480, by omega⟩
  by_cases h6600 : n < 6720
  · exact (show 6600 + (n-6600) = n by omega) ▸ allLinksAt6600 ⟨n - 6600, by omega⟩
  by_cases h6720 : n < 6840
  · exact (show 6720 + (n-6720) = n by omega) ▸ allLinksAt6720 ⟨n - 6720, by omega⟩
  by_cases h6840 : n < 6960
  · exact (show 6840 + (n-6840) = n by omega) ▸ allLinksAt6840 ⟨n - 6840, by omega⟩
  by_cases h6960 : n < 7080
  · exact (show 6960 + (n-6960) = n by omega) ▸ allLinksAt6960 ⟨n - 6960, by omega⟩
  exact (show 7080 + (n-7080) = n by omega) ▸ allLinksAt7080 ⟨n - 7080, by omega⟩
private lemma allLinksFrom7200 (n : ℕ) (lo : 7200 ≤ n) (hi : n < 7225) : link n := by
  exact (show 7200 + (n-7200) = n by omega) ▸ allLinksAt7200 ⟨n - 7200, by omega⟩
private lemma allLinks (n : ℕ) (lo : 0 ≤ n) (hi : n < 7225) : link n := by
  by_cases h0 : n < 1440
  · exact allLinksFrom0 n (by omega) (by omega)
  by_cases h1440 : n < 2880
  · exact allLinksFrom1440 n (by omega) (by omega)
  by_cases h2880 : n < 4320
  · exact allLinksFrom2880 n (by omega) (by omega)
  by_cases h4320 : n < 5760
  · exact allLinksFrom4320 n (by omega) (by omega)
  by_cases h5760 : n < 7200
  · exact allLinksFrom5760 n (by omega) (by omega)
  exact allLinksFrom7200 n (by omega) (by omega)
private def testU (j : ℕ) := let u := Fin.ofNat 1764 j
  okU u → valid (lead u) (box u) ∧ ∀ k : K, (n (lead u)).natAbs ≤ sizeBefore k →
    (complete (box u) (bands (down k)) ↔ leadMem (up k) u)
private instance tDec (j : ℕ) : Decidable (testU j) := by unfold testU; infer_instance
private lemma allRectAt0 : ∀ u : Fin 28, testU (0 + u.val) := by decide +kernel
private lemma allRectAt28 : ∀ u : Fin 28, testU (28 + u.val) := by decide +kernel
private lemma allRectAt56 : ∀ u : Fin 28, testU (56 + u.val) := by decide +kernel
private lemma allRectAt84 : ∀ u : Fin 28, testU (84 + u.val) := by decide +kernel
private lemma allRectAt112 : ∀ u : Fin 28, testU (112 + u.val) := by decide +kernel
private lemma allRectAt140 : ∀ u : Fin 28, testU (140 + u.val) := by decide +kernel
private lemma allRectAt168 : ∀ u : Fin 28, testU (168 + u.val) := by decide +kernel
private lemma allRectAt196 : ∀ u : Fin 28, testU (196 + u.val) := by decide +kernel
private lemma allRectAt224 : ∀ u : Fin 28, testU (224 + u.val) := by decide +kernel
private lemma allRectAt252 : ∀ u : Fin 28, testU (252 + u.val) := by decide +kernel
private lemma allRectAt280 : ∀ u : Fin 28, testU (280 + u.val) := by decide +kernel
private lemma allRectAt308 : ∀ u : Fin 28, testU (308 + u.val) := by decide +kernel
private lemma allRectAt336 : ∀ u : Fin 28, testU (336 + u.val) := by decide +kernel
private lemma allRectAt364 : ∀ u : Fin 28, testU (364 + u.val) := by decide +kernel
private lemma allRectAt392 : ∀ u : Fin 28, testU (392 + u.val) := by decide +kernel
private lemma allRectAt420 : ∀ u : Fin 28, testU (420 + u.val) := by decide +kernel
private lemma allRectAt448 : ∀ u : Fin 28, testU (448 + u.val) := by decide +kernel
private lemma allRectAt476 : ∀ u : Fin 28, testU (476 + u.val) := by decide +kernel
private lemma allRectAt504 : ∀ u : Fin 28, testU (504 + u.val) := by decide +kernel
private lemma allRectAt532 : ∀ u : Fin 28, testU (532 + u.val) := by decide +kernel
private lemma allRectAt560 : ∀ u : Fin 28, testU (560 + u.val) := by decide +kernel
private lemma allRectAt588 : ∀ u : Fin 28, testU (588 + u.val) := by decide +kernel
private lemma allRectAt616 : ∀ u : Fin 28, testU (616 + u.val) := by decide +kernel
private lemma allRectAt644 : ∀ u : Fin 28, testU (644 + u.val) := by decide +kernel
private lemma allRectAt672 : ∀ u : Fin 28, testU (672 + u.val) := by decide +kernel
private lemma allRectAt700 : ∀ u : Fin 28, testU (700 + u.val) := by decide +kernel
private lemma allRectAt728 : ∀ u : Fin 28, testU (728 + u.val) := by decide +kernel
private lemma allRectAt756 : ∀ u : Fin 28, testU (756 + u.val) := by decide +kernel
private lemma allRectAt784 : ∀ u : Fin 28, testU (784 + u.val) := by decide +kernel
private lemma allRectAt812 : ∀ u : Fin 28, testU (812 + u.val) := by decide +kernel
private lemma allRectAt840 : ∀ u : Fin 28, testU (840 + u.val) := by decide +kernel
private lemma allRectAt868 : ∀ u : Fin 28, testU (868 + u.val) := by decide +kernel
private lemma allRectAt896 : ∀ u : Fin 28, testU (896 + u.val) := by decide +kernel
private lemma allRectAt924 : ∀ u : Fin 28, testU (924 + u.val) := by decide +kernel
private lemma allRectAt952 : ∀ u : Fin 28, testU (952 + u.val) := by decide +kernel
private lemma allRectAt980 : ∀ u : Fin 28, testU (980 + u.val) := by decide +kernel
private lemma allRectAt1008 : ∀ u : Fin 28, testU (1008 + u.val) := by decide +kernel
private lemma allRectAt1036 : ∀ u : Fin 28, testU (1036 + u.val) := by decide +kernel
private lemma allRectAt1064 : ∀ u : Fin 28, testU (1064 + u.val) := by decide +kernel
private lemma allRectAt1092 : ∀ u : Fin 28, testU (1092 + u.val) := by decide +kernel
private lemma allRectAt1120 : ∀ u : Fin 28, testU (1120 + u.val) := by decide +kernel
private lemma allRectAt1148 : ∀ u : Fin 28, testU (1148 + u.val) := by decide +kernel
private lemma allRectAt1176 : ∀ u : Fin 28, testU (1176 + u.val) := by decide +kernel
private lemma allRectAt1204 : ∀ u : Fin 28, testU (1204 + u.val) := by decide +kernel
private lemma allRectAt1232 : ∀ u : Fin 28, testU (1232 + u.val) := by decide +kernel
private lemma allRectAt1260 : ∀ u : Fin 28, testU (1260 + u.val) := by decide +kernel
private lemma allRectAt1288 : ∀ u : Fin 28, testU (1288 + u.val) := by decide +kernel
private lemma allRectAt1316 : ∀ u : Fin 28, testU (1316 + u.val) := by decide +kernel
private lemma allRectAt1344 : ∀ u : Fin 28, testU (1344 + u.val) := by decide +kernel
private lemma allRectAt1372 : ∀ u : Fin 28, testU (1372 + u.val) := by decide +kernel
private lemma allRectAt1400 : ∀ u : Fin 28, testU (1400 + u.val) := by decide +kernel
private lemma allRectAt1428 : ∀ u : Fin 28, testU (1428 + u.val) := by decide +kernel
private lemma allRectAt1456 : ∀ u : Fin 28, testU (1456 + u.val) := by decide +kernel
private lemma allRectAt1484 : ∀ u : Fin 28, testU (1484 + u.val) := by decide +kernel
private lemma allRectAt1512 : ∀ u : Fin 28, testU (1512 + u.val) := by decide +kernel
private lemma allRectAt1540 : ∀ u : Fin 28, testU (1540 + u.val) := by decide +kernel
private lemma allRectAt1568 : ∀ u : Fin 28, testU (1568 + u.val) := by decide +kernel
private lemma allRectAt1596 : ∀ u : Fin 28, testU (1596 + u.val) := by decide +kernel
private lemma allRectAt1624 : ∀ u : Fin 28, testU (1624 + u.val) := by decide +kernel
private lemma allRectAt1652 : ∀ u : Fin 28, testU (1652 + u.val) := by decide +kernel
private lemma allRectAt1680 : ∀ u : Fin 28, testU (1680 + u.val) := by decide +kernel
private lemma allRectAt1708 : ∀ u : Fin 28, testU (1708 + u.val) := by decide +kernel
private lemma allRectAt1736 : ∀ u : Fin 28, testU (1736 + u.val) := by decide +kernel
private lemma allRectFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 336) : testU n := by
  by_cases h0 : n < 28
  · exact (show 0 + (n-0) = n by omega) ▸ allRectAt0 ⟨n - 0, by omega⟩
  by_cases h28 : n < 56
  · exact (show 28 + (n-28) = n by omega) ▸ allRectAt28 ⟨n - 28, by omega⟩
  by_cases h56 : n < 84
  · exact (show 56 + (n-56) = n by omega) ▸ allRectAt56 ⟨n - 56, by omega⟩
  by_cases h84 : n < 112
  · exact (show 84 + (n-84) = n by omega) ▸ allRectAt84 ⟨n - 84, by omega⟩
  by_cases h112 : n < 140
  · exact (show 112 + (n-112) = n by omega) ▸ allRectAt112 ⟨n - 112, by omega⟩
  by_cases h140 : n < 168
  · exact (show 140 + (n-140) = n by omega) ▸ allRectAt140 ⟨n - 140, by omega⟩
  by_cases h168 : n < 196
  · exact (show 168 + (n-168) = n by omega) ▸ allRectAt168 ⟨n - 168, by omega⟩
  by_cases h196 : n < 224
  · exact (show 196 + (n-196) = n by omega) ▸ allRectAt196 ⟨n - 196, by omega⟩
  by_cases h224 : n < 252
  · exact (show 224 + (n-224) = n by omega) ▸ allRectAt224 ⟨n - 224, by omega⟩
  by_cases h252 : n < 280
  · exact (show 252 + (n-252) = n by omega) ▸ allRectAt252 ⟨n - 252, by omega⟩
  by_cases h280 : n < 308
  · exact (show 280 + (n-280) = n by omega) ▸ allRectAt280 ⟨n - 280, by omega⟩
  exact (show 308 + (n-308) = n by omega) ▸ allRectAt308 ⟨n - 308, by omega⟩
private lemma allRectFrom336 (n : ℕ) (lo : 336 ≤ n) (hi : n < 672) : testU n := by
  by_cases h336 : n < 364
  · exact (show 336 + (n-336) = n by omega) ▸ allRectAt336 ⟨n - 336, by omega⟩
  by_cases h364 : n < 392
  · exact (show 364 + (n-364) = n by omega) ▸ allRectAt364 ⟨n - 364, by omega⟩
  by_cases h392 : n < 420
  · exact (show 392 + (n-392) = n by omega) ▸ allRectAt392 ⟨n - 392, by omega⟩
  by_cases h420 : n < 448
  · exact (show 420 + (n-420) = n by omega) ▸ allRectAt420 ⟨n - 420, by omega⟩
  by_cases h448 : n < 476
  · exact (show 448 + (n-448) = n by omega) ▸ allRectAt448 ⟨n - 448, by omega⟩
  by_cases h476 : n < 504
  · exact (show 476 + (n-476) = n by omega) ▸ allRectAt476 ⟨n - 476, by omega⟩
  by_cases h504 : n < 532
  · exact (show 504 + (n-504) = n by omega) ▸ allRectAt504 ⟨n - 504, by omega⟩
  by_cases h532 : n < 560
  · exact (show 532 + (n-532) = n by omega) ▸ allRectAt532 ⟨n - 532, by omega⟩
  by_cases h560 : n < 588
  · exact (show 560 + (n-560) = n by omega) ▸ allRectAt560 ⟨n - 560, by omega⟩
  by_cases h588 : n < 616
  · exact (show 588 + (n-588) = n by omega) ▸ allRectAt588 ⟨n - 588, by omega⟩
  by_cases h616 : n < 644
  · exact (show 616 + (n-616) = n by omega) ▸ allRectAt616 ⟨n - 616, by omega⟩
  exact (show 644 + (n-644) = n by omega) ▸ allRectAt644 ⟨n - 644, by omega⟩
private lemma allRectFrom672 (n : ℕ) (lo : 672 ≤ n) (hi : n < 1008) : testU n := by
  by_cases h672 : n < 700
  · exact (show 672 + (n-672) = n by omega) ▸ allRectAt672 ⟨n - 672, by omega⟩
  by_cases h700 : n < 728
  · exact (show 700 + (n-700) = n by omega) ▸ allRectAt700 ⟨n - 700, by omega⟩
  by_cases h728 : n < 756
  · exact (show 728 + (n-728) = n by omega) ▸ allRectAt728 ⟨n - 728, by omega⟩
  by_cases h756 : n < 784
  · exact (show 756 + (n-756) = n by omega) ▸ allRectAt756 ⟨n - 756, by omega⟩
  by_cases h784 : n < 812
  · exact (show 784 + (n-784) = n by omega) ▸ allRectAt784 ⟨n - 784, by omega⟩
  by_cases h812 : n < 840
  · exact (show 812 + (n-812) = n by omega) ▸ allRectAt812 ⟨n - 812, by omega⟩
  by_cases h840 : n < 868
  · exact (show 840 + (n-840) = n by omega) ▸ allRectAt840 ⟨n - 840, by omega⟩
  by_cases h868 : n < 896
  · exact (show 868 + (n-868) = n by omega) ▸ allRectAt868 ⟨n - 868, by omega⟩
  by_cases h896 : n < 924
  · exact (show 896 + (n-896) = n by omega) ▸ allRectAt896 ⟨n - 896, by omega⟩
  by_cases h924 : n < 952
  · exact (show 924 + (n-924) = n by omega) ▸ allRectAt924 ⟨n - 924, by omega⟩
  by_cases h952 : n < 980
  · exact (show 952 + (n-952) = n by omega) ▸ allRectAt952 ⟨n - 952, by omega⟩
  exact (show 980 + (n-980) = n by omega) ▸ allRectAt980 ⟨n - 980, by omega⟩
private lemma allRectFrom1008 (n : ℕ) (lo : 1008 ≤ n) (hi : n < 1344) : testU n := by
  by_cases h1008 : n < 1036
  · exact (show 1008 + (n-1008) = n by omega) ▸ allRectAt1008 ⟨n - 1008, by omega⟩
  by_cases h1036 : n < 1064
  · exact (show 1036 + (n-1036) = n by omega) ▸ allRectAt1036 ⟨n - 1036, by omega⟩
  by_cases h1064 : n < 1092
  · exact (show 1064 + (n-1064) = n by omega) ▸ allRectAt1064 ⟨n - 1064, by omega⟩
  by_cases h1092 : n < 1120
  · exact (show 1092 + (n-1092) = n by omega) ▸ allRectAt1092 ⟨n - 1092, by omega⟩
  by_cases h1120 : n < 1148
  · exact (show 1120 + (n-1120) = n by omega) ▸ allRectAt1120 ⟨n - 1120, by omega⟩
  by_cases h1148 : n < 1176
  · exact (show 1148 + (n-1148) = n by omega) ▸ allRectAt1148 ⟨n - 1148, by omega⟩
  by_cases h1176 : n < 1204
  · exact (show 1176 + (n-1176) = n by omega) ▸ allRectAt1176 ⟨n - 1176, by omega⟩
  by_cases h1204 : n < 1232
  · exact (show 1204 + (n-1204) = n by omega) ▸ allRectAt1204 ⟨n - 1204, by omega⟩
  by_cases h1232 : n < 1260
  · exact (show 1232 + (n-1232) = n by omega) ▸ allRectAt1232 ⟨n - 1232, by omega⟩
  by_cases h1260 : n < 1288
  · exact (show 1260 + (n-1260) = n by omega) ▸ allRectAt1260 ⟨n - 1260, by omega⟩
  by_cases h1288 : n < 1316
  · exact (show 1288 + (n-1288) = n by omega) ▸ allRectAt1288 ⟨n - 1288, by omega⟩
  exact (show 1316 + (n-1316) = n by omega) ▸ allRectAt1316 ⟨n - 1316, by omega⟩
private lemma allRectFrom1344 (n : ℕ) (lo : 1344 ≤ n) (hi : n < 1680) : testU n := by
  by_cases h1344 : n < 1372
  · exact (show 1344 + (n-1344) = n by omega) ▸ allRectAt1344 ⟨n - 1344, by omega⟩
  by_cases h1372 : n < 1400
  · exact (show 1372 + (n-1372) = n by omega) ▸ allRectAt1372 ⟨n - 1372, by omega⟩
  by_cases h1400 : n < 1428
  · exact (show 1400 + (n-1400) = n by omega) ▸ allRectAt1400 ⟨n - 1400, by omega⟩
  by_cases h1428 : n < 1456
  · exact (show 1428 + (n-1428) = n by omega) ▸ allRectAt1428 ⟨n - 1428, by omega⟩
  by_cases h1456 : n < 1484
  · exact (show 1456 + (n-1456) = n by omega) ▸ allRectAt1456 ⟨n - 1456, by omega⟩
  by_cases h1484 : n < 1512
  · exact (show 1484 + (n-1484) = n by omega) ▸ allRectAt1484 ⟨n - 1484, by omega⟩
  by_cases h1512 : n < 1540
  · exact (show 1512 + (n-1512) = n by omega) ▸ allRectAt1512 ⟨n - 1512, by omega⟩
  by_cases h1540 : n < 1568
  · exact (show 1540 + (n-1540) = n by omega) ▸ allRectAt1540 ⟨n - 1540, by omega⟩
  by_cases h1568 : n < 1596
  · exact (show 1568 + (n-1568) = n by omega) ▸ allRectAt1568 ⟨n - 1568, by omega⟩
  by_cases h1596 : n < 1624
  · exact (show 1596 + (n-1596) = n by omega) ▸ allRectAt1596 ⟨n - 1596, by omega⟩
  by_cases h1624 : n < 1652
  · exact (show 1624 + (n-1624) = n by omega) ▸ allRectAt1624 ⟨n - 1624, by omega⟩
  exact (show 1652 + (n-1652) = n by omega) ▸ allRectAt1652 ⟨n - 1652, by omega⟩
private lemma allRectFrom1680 (n : ℕ) (lo : 1680 ≤ n) (hi : n < 1764) : testU n := by
  by_cases h1680 : n < 1708
  · exact (show 1680 + (n-1680) = n by omega) ▸ allRectAt1680 ⟨n - 1680, by omega⟩
  by_cases h1708 : n < 1736
  · exact (show 1708 + (n-1708) = n by omega) ▸ allRectAt1708 ⟨n - 1708, by omega⟩
  exact (show 1736 + (n-1736) = n by omega) ▸ allRectAt1736 ⟨n - 1736, by omega⟩
private lemma allRect (n : ℕ) (lo : 0 ≤ n) (hi : n < 1764) : testU n := by
  by_cases h0 : n < 336
  · exact allRectFrom0 n (by omega) (by omega)
  by_cases h336 : n < 672
  · exact allRectFrom336 n (by omega) (by omega)
  by_cases h672 : n < 1008
  · exact allRectFrom672 n (by omega) (by omega)
  by_cases h1008 : n < 1344
  · exact allRectFrom1008 n (by omega) (by omega)
  by_cases h1344 : n < 1680
  · exact allRectFrom1344 n (by omega) (by omega)
  exact allRectFrom1680 n (by omega) (by omega)
private lemma step (k : K) (z : E) : z ∈ region (bands (up k)) ↔
    z ∈ region (bands (down k)) ∨ z≠0 ∧ covers (region (bands (down k))) z := by
  let L := region (bands (down k))
  have max := (by decide : ∀ k : K, sizeBefore k ≤ 1267) k
  by_cases hb : bounded z
  · obtain ⟨i,rfl⟩ := gridAll _ hb
    let z := atGrid i; let u := normal i; let w := lead u
    have l := allLinks i.val (Nat.zero_le _) i.isLt
    change link i.val at l
    have ident : Fin.ofNat 7225 i.val = i := by simp
    unfold link at l; simp only [ident] at l
    rw [gridMembership,gridMembership,←which_eq,←which_eq]
    change which (up k) i = true ↔ which (down k) i = true ∨ z≠0 ∧ covers L z
    rw [l.1 k,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]; apply or_congr_right
    have equiv (hp : 0 < n z) (sz : (n z).natAbs ≤ sizeBefore k) :
        leadMem (up k) u ↔ covers L z := by
      obtain ⟨ok,nn,d1,d2⟩ := l.2 hp (sz.trans max)
      have nz : z≠0 := by intro eq; rw [eq] at hp; exact (by decide : ¬0<n 0) hp
      have nw : w≠0 := by
        intro eq; change n w = n z at nn; rw [eq] at nn; exact (by decide : ¬0<n 0) (nn ▸ hp)
      have r := allRect u.val (Nat.zero_le _) u.isLt
      have ru : Fin.ofNat 1764 u.val=u := by simp
      unfold testU at r; simp only [ru] at r; obtain ⟨v,t⟩ := r ok
      rw [←t k (by rw [nn]; exact sz),complete_iff w nw (box u) v]
      have zw : z ∣ w := by simpa using (residue_eq z w 0 nz).mp d1
      have wz : w ∣ z := by simpa using (residue_eq w z 0 nw).mp d2
      exact ⟨fun H x => by obtain ⟨y,hy,h⟩ := H x; exact ⟨y,hy,zw.trans h⟩,
        fun H x => by obtain ⟨y,hy,h⟩ := H x; exact ⟨y,hy,wz.trans h⟩⟩
    constructor
    · rintro ⟨⟨hp,sz⟩,hm⟩; refine ⟨?_,(equiv hp sz).mp hm⟩
      intro e; change 0 < n z at hp; rw [e] at hp; exact (by decide : ¬0<n 0) hp
    · rintro ⟨nz,cv⟩; have hp := npos z nz
      have sz := (small L z nz cv).trans (boundCount k)
      exact ⟨⟨hp,sz⟩,(equiv hp sz).mpr cv⟩
  · constructor
    · intro h; exact (hb (contained _ _ h)).elim
    · rintro (h|⟨nz,cv⟩)
      · exact (hb (contained _ _ h)).elim
      · exact (hb (limit z nz ((small L z nz cv).trans ((boundCount k).trans max)))).elim
private lemma stageEq (k : S) : stage k.val = ↑(region (bands k)) := by
  have h (i : ℕ) (hi : i < 7) : stage i = ↑(region (bands ⟨i,hi⟩)) := by
    induction i with
    | zero => ext z; simp [stage,bands,set0,region,points,segment,pt,List.range_succ]
    | succ i ih =>
      let j : K := ⟨i,by omega⟩; ext z
      change (z ∈ stage i ∨ z ≠ 0 ∧ covers (stage i) z) ↔ z ∈ region (bands (up j))
      rw [ih (by omega)]; exact (step j z).symm
  exact h k.val k.isLt
private def newAt (k : K) (i : G) := which (up k) i && !(which (down k) i)
private lemma new_iff (k : K) (i : G) : newAt k i = true ↔ atGrid i ∈ layer k.val := by
  change _ ↔ atGrid i ∈ stage (up k).val ∧ atGrid i ∉ stage (down k).val
  rw [stageEq,stageEq]; simp only [SetLike.mem_coe,gridMembership,newAt,←which_eq,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff]
private noncomputable def equivLayer (k : K) : {i : G // newAt k i = true} ≃ layer k.val :=
  Equiv.ofBijective (fun i => ⟨atGrid i.val,(new_iff ..).mp i.property⟩) ⟨fun a b h =>
    Subtype.ext (gridInj (congrArg Subtype.val h)),fun z => by
      have hh := z.property.1; change z.val ∈ stage (up k).val at hh; rw [stageEq] at hh
      obtain ⟨i,hi⟩ := gridAll z.val (contained _ _ hh)
      exact ⟨⟨i,(new_iff k i).mpr (hi ▸ z.property)⟩,Subtype.ext hi⟩⟩
public def count : K → ℕ := ![6,24,84,276,876,2712]
public def least : K → ℤ := ![1,3,9,27,81,243]
public def greatest : K → ℤ := ![1,7,31,112,373,1183]
private def boundedTest (j : ℕ) := let i := Fin.ofNat 7225 j
  ∀ k : K, newAt k i = true → least k ≤ n (atGrid i) ∧ n (atGrid i) ≤ greatest k
private instance bdec (j : ℕ) : Decidable (boundedTest j) := by unfold boundedTest; infer_instance
private lemma allBoundsAt0 : ∀ u : Fin 160, boundedTest (0 + u.val) := by decide +kernel
private lemma allBoundsAt160 : ∀ u : Fin 160, boundedTest (160 + u.val) := by decide +kernel
private lemma allBoundsAt320 : ∀ u : Fin 160, boundedTest (320 + u.val) := by decide +kernel
private lemma allBoundsAt480 : ∀ u : Fin 160, boundedTest (480 + u.val) := by decide +kernel
private lemma allBoundsAt640 : ∀ u : Fin 160, boundedTest (640 + u.val) := by decide +kernel
private lemma allBoundsAt800 : ∀ u : Fin 160, boundedTest (800 + u.val) := by decide +kernel
private lemma allBoundsAt960 : ∀ u : Fin 160, boundedTest (960 + u.val) := by decide +kernel
private lemma allBoundsAt1120 : ∀ u : Fin 160, boundedTest (1120 + u.val) := by decide +kernel
private lemma allBoundsAt1280 : ∀ u : Fin 160, boundedTest (1280 + u.val) := by decide +kernel
private lemma allBoundsAt1440 : ∀ u : Fin 160, boundedTest (1440 + u.val) := by decide +kernel
private lemma allBoundsAt1600 : ∀ u : Fin 160, boundedTest (1600 + u.val) := by decide +kernel
private lemma allBoundsAt1760 : ∀ u : Fin 160, boundedTest (1760 + u.val) := by decide +kernel
private lemma allBoundsAt1920 : ∀ u : Fin 160, boundedTest (1920 + u.val) := by decide +kernel
private lemma allBoundsAt2080 : ∀ u : Fin 160, boundedTest (2080 + u.val) := by decide +kernel
private lemma allBoundsAt2240 : ∀ u : Fin 160, boundedTest (2240 + u.val) := by decide +kernel
private lemma allBoundsAt2400 : ∀ u : Fin 160, boundedTest (2400 + u.val) := by decide +kernel
private lemma allBoundsAt2560 : ∀ u : Fin 160, boundedTest (2560 + u.val) := by decide +kernel
private lemma allBoundsAt2720 : ∀ u : Fin 160, boundedTest (2720 + u.val) := by decide +kernel
private lemma allBoundsAt2880 : ∀ u : Fin 160, boundedTest (2880 + u.val) := by decide +kernel
private lemma allBoundsAt3040 : ∀ u : Fin 160, boundedTest (3040 + u.val) := by decide +kernel
private lemma allBoundsAt3200 : ∀ u : Fin 160, boundedTest (3200 + u.val) := by decide +kernel
private lemma allBoundsAt3360 : ∀ u : Fin 160, boundedTest (3360 + u.val) := by decide +kernel
private lemma allBoundsAt3520 : ∀ u : Fin 160, boundedTest (3520 + u.val) := by decide +kernel
private lemma allBoundsAt3680 : ∀ u : Fin 160, boundedTest (3680 + u.val) := by decide +kernel
private lemma allBoundsAt3840 : ∀ u : Fin 160, boundedTest (3840 + u.val) := by decide +kernel
private lemma allBoundsAt4000 : ∀ u : Fin 160, boundedTest (4000 + u.val) := by decide +kernel
private lemma allBoundsAt4160 : ∀ u : Fin 160, boundedTest (4160 + u.val) := by decide +kernel
private lemma allBoundsAt4320 : ∀ u : Fin 160, boundedTest (4320 + u.val) := by decide +kernel
private lemma allBoundsAt4480 : ∀ u : Fin 160, boundedTest (4480 + u.val) := by decide +kernel
private lemma allBoundsAt4640 : ∀ u : Fin 160, boundedTest (4640 + u.val) := by decide +kernel
private lemma allBoundsAt4800 : ∀ u : Fin 160, boundedTest (4800 + u.val) := by decide +kernel
private lemma allBoundsAt4960 : ∀ u : Fin 160, boundedTest (4960 + u.val) := by decide +kernel
private lemma allBoundsAt5120 : ∀ u : Fin 160, boundedTest (5120 + u.val) := by decide +kernel
private lemma allBoundsAt5280 : ∀ u : Fin 160, boundedTest (5280 + u.val) := by decide +kernel
private lemma allBoundsAt5440 : ∀ u : Fin 160, boundedTest (5440 + u.val) := by decide +kernel
private lemma allBoundsAt5600 : ∀ u : Fin 160, boundedTest (5600 + u.val) := by decide +kernel
private lemma allBoundsAt5760 : ∀ u : Fin 160, boundedTest (5760 + u.val) := by decide +kernel
private lemma allBoundsAt5920 : ∀ u : Fin 160, boundedTest (5920 + u.val) := by decide +kernel
private lemma allBoundsAt6080 : ∀ u : Fin 160, boundedTest (6080 + u.val) := by decide +kernel
private lemma allBoundsAt6240 : ∀ u : Fin 160, boundedTest (6240 + u.val) := by decide +kernel
private lemma allBoundsAt6400 : ∀ u : Fin 160, boundedTest (6400 + u.val) := by decide +kernel
private lemma allBoundsAt6560 : ∀ u : Fin 160, boundedTest (6560 + u.val) := by decide +kernel
private lemma allBoundsAt6720 : ∀ u : Fin 160, boundedTest (6720 + u.val) := by decide +kernel
private lemma allBoundsAt6880 : ∀ u : Fin 160, boundedTest (6880 + u.val) := by decide +kernel
private lemma allBoundsAt7040 : ∀ u : Fin 160, boundedTest (7040 + u.val) := by decide +kernel
private lemma allBoundsAt7200 : ∀ u : Fin 25, boundedTest (7200 + u.val) := by decide +kernel
private lemma allBoundsFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 1920) : boundedTest n := by
  by_cases h0 : n < 160
  · exact (show 0 + (n-0) = n by omega) ▸ allBoundsAt0 ⟨n - 0, by omega⟩
  by_cases h160 : n < 320
  · exact (show 160 + (n-160) = n by omega) ▸ allBoundsAt160 ⟨n - 160, by omega⟩
  by_cases h320 : n < 480
  · exact (show 320 + (n-320) = n by omega) ▸ allBoundsAt320 ⟨n - 320, by omega⟩
  by_cases h480 : n < 640
  · exact (show 480 + (n-480) = n by omega) ▸ allBoundsAt480 ⟨n - 480, by omega⟩
  by_cases h640 : n < 800
  · exact (show 640 + (n-640) = n by omega) ▸ allBoundsAt640 ⟨n - 640, by omega⟩
  by_cases h800 : n < 960
  · exact (show 800 + (n-800) = n by omega) ▸ allBoundsAt800 ⟨n - 800, by omega⟩
  by_cases h960 : n < 1120
  · exact (show 960 + (n-960) = n by omega) ▸ allBoundsAt960 ⟨n - 960, by omega⟩
  by_cases h1120 : n < 1280
  · exact (show 1120 + (n-1120) = n by omega) ▸ allBoundsAt1120 ⟨n - 1120, by omega⟩
  by_cases h1280 : n < 1440
  · exact (show 1280 + (n-1280) = n by omega) ▸ allBoundsAt1280 ⟨n - 1280, by omega⟩
  by_cases h1440 : n < 1600
  · exact (show 1440 + (n-1440) = n by omega) ▸ allBoundsAt1440 ⟨n - 1440, by omega⟩
  by_cases h1600 : n < 1760
  · exact (show 1600 + (n-1600) = n by omega) ▸ allBoundsAt1600 ⟨n - 1600, by omega⟩
  exact (show 1760 + (n-1760) = n by omega) ▸ allBoundsAt1760 ⟨n - 1760, by omega⟩
private lemma allBoundsFrom1920 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 3840) : boundedTest n := by
  by_cases h1920 : n < 2080
  · exact (show 1920 + (n-1920) = n by omega) ▸ allBoundsAt1920 ⟨n - 1920, by omega⟩
  by_cases h2080 : n < 2240
  · exact (show 2080 + (n-2080) = n by omega) ▸ allBoundsAt2080 ⟨n - 2080, by omega⟩
  by_cases h2240 : n < 2400
  · exact (show 2240 + (n-2240) = n by omega) ▸ allBoundsAt2240 ⟨n - 2240, by omega⟩
  by_cases h2400 : n < 2560
  · exact (show 2400 + (n-2400) = n by omega) ▸ allBoundsAt2400 ⟨n - 2400, by omega⟩
  by_cases h2560 : n < 2720
  · exact (show 2560 + (n-2560) = n by omega) ▸ allBoundsAt2560 ⟨n - 2560, by omega⟩
  by_cases h2720 : n < 2880
  · exact (show 2720 + (n-2720) = n by omega) ▸ allBoundsAt2720 ⟨n - 2720, by omega⟩
  by_cases h2880 : n < 3040
  · exact (show 2880 + (n-2880) = n by omega) ▸ allBoundsAt2880 ⟨n - 2880, by omega⟩
  by_cases h3040 : n < 3200
  · exact (show 3040 + (n-3040) = n by omega) ▸ allBoundsAt3040 ⟨n - 3040, by omega⟩
  by_cases h3200 : n < 3360
  · exact (show 3200 + (n-3200) = n by omega) ▸ allBoundsAt3200 ⟨n - 3200, by omega⟩
  by_cases h3360 : n < 3520
  · exact (show 3360 + (n-3360) = n by omega) ▸ allBoundsAt3360 ⟨n - 3360, by omega⟩
  by_cases h3520 : n < 3680
  · exact (show 3520 + (n-3520) = n by omega) ▸ allBoundsAt3520 ⟨n - 3520, by omega⟩
  exact (show 3680 + (n-3680) = n by omega) ▸ allBoundsAt3680 ⟨n - 3680, by omega⟩
private lemma allBoundsFrom3840 (n : ℕ) (lo : 3840 ≤ n) (hi : n < 5760) : boundedTest n := by
  by_cases h3840 : n < 4000
  · exact (show 3840 + (n-3840) = n by omega) ▸ allBoundsAt3840 ⟨n - 3840, by omega⟩
  by_cases h4000 : n < 4160
  · exact (show 4000 + (n-4000) = n by omega) ▸ allBoundsAt4000 ⟨n - 4000, by omega⟩
  by_cases h4160 : n < 4320
  · exact (show 4160 + (n-4160) = n by omega) ▸ allBoundsAt4160 ⟨n - 4160, by omega⟩
  by_cases h4320 : n < 4480
  · exact (show 4320 + (n-4320) = n by omega) ▸ allBoundsAt4320 ⟨n - 4320, by omega⟩
  by_cases h4480 : n < 4640
  · exact (show 4480 + (n-4480) = n by omega) ▸ allBoundsAt4480 ⟨n - 4480, by omega⟩
  by_cases h4640 : n < 4800
  · exact (show 4640 + (n-4640) = n by omega) ▸ allBoundsAt4640 ⟨n - 4640, by omega⟩
  by_cases h4800 : n < 4960
  · exact (show 4800 + (n-4800) = n by omega) ▸ allBoundsAt4800 ⟨n - 4800, by omega⟩
  by_cases h4960 : n < 5120
  · exact (show 4960 + (n-4960) = n by omega) ▸ allBoundsAt4960 ⟨n - 4960, by omega⟩
  by_cases h5120 : n < 5280
  · exact (show 5120 + (n-5120) = n by omega) ▸ allBoundsAt5120 ⟨n - 5120, by omega⟩
  by_cases h5280 : n < 5440
  · exact (show 5280 + (n-5280) = n by omega) ▸ allBoundsAt5280 ⟨n - 5280, by omega⟩
  by_cases h5440 : n < 5600
  · exact (show 5440 + (n-5440) = n by omega) ▸ allBoundsAt5440 ⟨n - 5440, by omega⟩
  exact (show 5600 + (n-5600) = n by omega) ▸ allBoundsAt5600 ⟨n - 5600, by omega⟩
private lemma allBoundsFrom5760 (n : ℕ) (lo : 5760 ≤ n) (hi : n < 7225) : boundedTest n := by
  by_cases h5760 : n < 5920
  · exact (show 5760 + (n-5760) = n by omega) ▸ allBoundsAt5760 ⟨n - 5760, by omega⟩
  by_cases h5920 : n < 6080
  · exact (show 5920 + (n-5920) = n by omega) ▸ allBoundsAt5920 ⟨n - 5920, by omega⟩
  by_cases h6080 : n < 6240
  · exact (show 6080 + (n-6080) = n by omega) ▸ allBoundsAt6080 ⟨n - 6080, by omega⟩
  by_cases h6240 : n < 6400
  · exact (show 6240 + (n-6240) = n by omega) ▸ allBoundsAt6240 ⟨n - 6240, by omega⟩
  by_cases h6400 : n < 6560
  · exact (show 6400 + (n-6400) = n by omega) ▸ allBoundsAt6400 ⟨n - 6400, by omega⟩
  by_cases h6560 : n < 6720
  · exact (show 6560 + (n-6560) = n by omega) ▸ allBoundsAt6560 ⟨n - 6560, by omega⟩
  by_cases h6720 : n < 6880
  · exact (show 6720 + (n-6720) = n by omega) ▸ allBoundsAt6720 ⟨n - 6720, by omega⟩
  by_cases h6880 : n < 7040
  · exact (show 6880 + (n-6880) = n by omega) ▸ allBoundsAt6880 ⟨n - 6880, by omega⟩
  by_cases h7040 : n < 7200
  · exact (show 7040 + (n-7040) = n by omega) ▸ allBoundsAt7040 ⟨n - 7040, by omega⟩
  exact (show 7200 + (n-7200) = n by omega) ▸ allBoundsAt7200 ⟨n - 7200, by omega⟩
private lemma allBounds (n : ℕ) (lo : 0 ≤ n) (hi : n < 7225) : boundedTest n := by
  by_cases h0 : n < 1920
  · exact allBoundsFrom0 n (by omega) (by omega)
  by_cases h1920 : n < 3840
  · exact allBoundsFrom1920 n (by omega) (by omega)
  by_cases h3840 : n < 5760
  · exact allBoundsFrom3840 n (by omega) (by omega)
  exact allBoundsFrom5760 n (by omega) (by omega)
private lemma mathBounds (k : K) (z : layer k.val) : least k ≤ n z.val ∧ n z.val ≤ greatest k := by
  obtain ⟨i,rfl⟩ := (equivLayer k).surjective z
  change least k ≤ n (atGrid i.val) ∧ n (atGrid i.val) ≤ greatest k
  have h := allBounds i.val.val (Nat.zero_le _) i.val.isLt
  simpa [boundedTest] using (show least k ≤ _ ∧ _ ≤ greatest k from (by simpa [boundedTest]
    using h :
    ∀ k, newAt k i.val → least k ≤ n (atGrid i.val) ∧ n (atGrid i.val) ≤ greatest k) k i.property)
private def loW : K → G := ![3526, 3441, 3354, 3099, 2838, 2073]
private def hiW : K → G := ![3526, 3355, 3097, 2584, 1810, 271]
private def images (u : ℤ) (v : ℤ) : Finset E :=
  {⟨u,v⟩,⟨-v,u-v⟩,⟨v-u,-u⟩,⟨-u,-v⟩,⟨v,v-u⟩,⟨u-v,u⟩}
private lemma sixUnits (u : E) : IsUnit u ↔ u ∈ images 1 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,Int.isUnit_iff]
  rw [show u.norm = u.re ^ 2 - u.re * u.im + u.im ^ 2 from n_eq u]
  rcases u with ⟨x,y⟩; constructor
  · intro h
    change x^2-x*y+y^2=1 ∨ x^2-x*y+y^2= -1 at h
    have hx : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> by_contra! bad <;> rcases h with h|h <;> nlinarith [sq_nonneg (2*y-x)]
    have hy : -1 ≤ y ∧ y ≤ 1 := by
      constructor <;> by_contra! bad <;> rcases h with h|h <;> nlinarith [sq_nonneg (2*x-y)]
    obtain ⟨x0,x1⟩ := hx; obtain ⟨y0,y1⟩ := hy
    interval_cases x <;> interval_cases y <;> norm_num [images,QuadraticAlgebra.ext_iff] at *
  · intro h; simp only [images,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide +kernel
public abbrev associate (x z : E) := Associated x z
private lemma associate_iff (x z : E) : associate x z ↔ ∃ u : E, IsUnit u ∧ z = u*x := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.isUnit, mul_comm _ _⟩
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, mul_comm _ _⟩
private lemma sixImages (a b : ℤ) (z : E) : z∈images a b ↔ associate ⟨a,b⟩ z := by
  rw [associate_iff]; unfold images; simp only [mem_insert,mem_singleton]
  simp only [sixUnits,images,mem_insert,mem_singleton,or_and_right,exists_or]
  have equal (a b c d : ℤ) : (⟨a,b⟩ : E) * ⟨c,d⟩ = ⟨a*c-b*d,a*d+b*c-b*d⟩ := by
    ext <;> simp <;> ring
  simp [equal,sub_eq_add_neg,add_comm,add_assoc,or_left_comm]
public def nineteen := images 19 0
public def others := images 21 5 ∪ images 16 (-5)
private def at361 (j : ℕ) := let i := Fin.ofNat 7225 j
  n (atGrid i) = 361 → (atGrid i ∈ nineteen ↔ newAt 5 i) ∧
    (atGrid i ∈ others ↔ newAt 4 i) ∧ (atGrid i ∈ nineteen ∨ atGrid i ∈ others)
private instance atDec (j : ℕ) : Decidable (at361 j) := by unfold at361; infer_instance
private lemma sameNormAt0 : ∀ u : Fin 160, at361 (0 + u.val) := by decide +kernel
private lemma sameNormAt160 : ∀ u : Fin 160, at361 (160 + u.val) := by decide +kernel
private lemma sameNormAt320 : ∀ u : Fin 160, at361 (320 + u.val) := by decide +kernel
private lemma sameNormAt480 : ∀ u : Fin 160, at361 (480 + u.val) := by decide +kernel
private lemma sameNormAt640 : ∀ u : Fin 160, at361 (640 + u.val) := by decide +kernel
private lemma sameNormAt800 : ∀ u : Fin 160, at361 (800 + u.val) := by decide +kernel
private lemma sameNormAt960 : ∀ u : Fin 160, at361 (960 + u.val) := by decide +kernel
private lemma sameNormAt1120 : ∀ u : Fin 160, at361 (1120 + u.val) := by decide +kernel
private lemma sameNormAt1280 : ∀ u : Fin 160, at361 (1280 + u.val) := by decide +kernel
private lemma sameNormAt1440 : ∀ u : Fin 160, at361 (1440 + u.val) := by decide +kernel
private lemma sameNormAt1600 : ∀ u : Fin 160, at361 (1600 + u.val) := by decide +kernel
private lemma sameNormAt1760 : ∀ u : Fin 160, at361 (1760 + u.val) := by decide +kernel
private lemma sameNormAt1920 : ∀ u : Fin 160, at361 (1920 + u.val) := by decide +kernel
private lemma sameNormAt2080 : ∀ u : Fin 160, at361 (2080 + u.val) := by decide +kernel
private lemma sameNormAt2240 : ∀ u : Fin 160, at361 (2240 + u.val) := by decide +kernel
private lemma sameNormAt2400 : ∀ u : Fin 160, at361 (2400 + u.val) := by decide +kernel
private lemma sameNormAt2560 : ∀ u : Fin 160, at361 (2560 + u.val) := by decide +kernel
private lemma sameNormAt2720 : ∀ u : Fin 160, at361 (2720 + u.val) := by decide +kernel
private lemma sameNormAt2880 : ∀ u : Fin 160, at361 (2880 + u.val) := by decide +kernel
private lemma sameNormAt3040 : ∀ u : Fin 160, at361 (3040 + u.val) := by decide +kernel
private lemma sameNormAt3200 : ∀ u : Fin 160, at361 (3200 + u.val) := by decide +kernel
private lemma sameNormAt3360 : ∀ u : Fin 160, at361 (3360 + u.val) := by decide +kernel
private lemma sameNormAt3520 : ∀ u : Fin 160, at361 (3520 + u.val) := by decide +kernel
private lemma sameNormAt3680 : ∀ u : Fin 160, at361 (3680 + u.val) := by decide +kernel
private lemma sameNormAt3840 : ∀ u : Fin 160, at361 (3840 + u.val) := by decide +kernel
private lemma sameNormAt4000 : ∀ u : Fin 160, at361 (4000 + u.val) := by decide +kernel
private lemma sameNormAt4160 : ∀ u : Fin 160, at361 (4160 + u.val) := by decide +kernel
private lemma sameNormAt4320 : ∀ u : Fin 160, at361 (4320 + u.val) := by decide +kernel
private lemma sameNormAt4480 : ∀ u : Fin 160, at361 (4480 + u.val) := by decide +kernel
private lemma sameNormAt4640 : ∀ u : Fin 160, at361 (4640 + u.val) := by decide +kernel
private lemma sameNormAt4800 : ∀ u : Fin 160, at361 (4800 + u.val) := by decide +kernel
private lemma sameNormAt4960 : ∀ u : Fin 160, at361 (4960 + u.val) := by decide +kernel
private lemma sameNormAt5120 : ∀ u : Fin 160, at361 (5120 + u.val) := by decide +kernel
private lemma sameNormAt5280 : ∀ u : Fin 160, at361 (5280 + u.val) := by decide +kernel
private lemma sameNormAt5440 : ∀ u : Fin 160, at361 (5440 + u.val) := by decide +kernel
private lemma sameNormAt5600 : ∀ u : Fin 160, at361 (5600 + u.val) := by decide +kernel
private lemma sameNormAt5760 : ∀ u : Fin 160, at361 (5760 + u.val) := by decide +kernel
private lemma sameNormAt5920 : ∀ u : Fin 160, at361 (5920 + u.val) := by decide +kernel
private lemma sameNormAt6080 : ∀ u : Fin 160, at361 (6080 + u.val) := by decide +kernel
private lemma sameNormAt6240 : ∀ u : Fin 160, at361 (6240 + u.val) := by decide +kernel
private lemma sameNormAt6400 : ∀ u : Fin 160, at361 (6400 + u.val) := by decide +kernel
private lemma sameNormAt6560 : ∀ u : Fin 160, at361 (6560 + u.val) := by decide +kernel
private lemma sameNormAt6720 : ∀ u : Fin 160, at361 (6720 + u.val) := by decide +kernel
private lemma sameNormAt6880 : ∀ u : Fin 160, at361 (6880 + u.val) := by decide +kernel
private lemma sameNormAt7040 : ∀ u : Fin 160, at361 (7040 + u.val) := by decide +kernel
private lemma sameNormAt7200 : ∀ u : Fin 25, at361 (7200 + u.val) := by decide +kernel
private lemma sameNormFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 1920) : at361 n := by
  by_cases h0 : n < 160
  · exact (show 0 + (n-0) = n by omega) ▸ sameNormAt0 ⟨n - 0, by omega⟩
  by_cases h160 : n < 320
  · exact (show 160 + (n-160) = n by omega) ▸ sameNormAt160 ⟨n - 160, by omega⟩
  by_cases h320 : n < 480
  · exact (show 320 + (n-320) = n by omega) ▸ sameNormAt320 ⟨n - 320, by omega⟩
  by_cases h480 : n < 640
  · exact (show 480 + (n-480) = n by omega) ▸ sameNormAt480 ⟨n - 480, by omega⟩
  by_cases h640 : n < 800
  · exact (show 640 + (n-640) = n by omega) ▸ sameNormAt640 ⟨n - 640, by omega⟩
  by_cases h800 : n < 960
  · exact (show 800 + (n-800) = n by omega) ▸ sameNormAt800 ⟨n - 800, by omega⟩
  by_cases h960 : n < 1120
  · exact (show 960 + (n-960) = n by omega) ▸ sameNormAt960 ⟨n - 960, by omega⟩
  by_cases h1120 : n < 1280
  · exact (show 1120 + (n-1120) = n by omega) ▸ sameNormAt1120 ⟨n - 1120, by omega⟩
  by_cases h1280 : n < 1440
  · exact (show 1280 + (n-1280) = n by omega) ▸ sameNormAt1280 ⟨n - 1280, by omega⟩
  by_cases h1440 : n < 1600
  · exact (show 1440 + (n-1440) = n by omega) ▸ sameNormAt1440 ⟨n - 1440, by omega⟩
  by_cases h1600 : n < 1760
  · exact (show 1600 + (n-1600) = n by omega) ▸ sameNormAt1600 ⟨n - 1600, by omega⟩
  exact (show 1760 + (n-1760) = n by omega) ▸ sameNormAt1760 ⟨n - 1760, by omega⟩
private lemma sameNormFrom1920 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 3840) : at361 n := by
  by_cases h1920 : n < 2080
  · exact (show 1920 + (n-1920) = n by omega) ▸ sameNormAt1920 ⟨n - 1920, by omega⟩
  by_cases h2080 : n < 2240
  · exact (show 2080 + (n-2080) = n by omega) ▸ sameNormAt2080 ⟨n - 2080, by omega⟩
  by_cases h2240 : n < 2400
  · exact (show 2240 + (n-2240) = n by omega) ▸ sameNormAt2240 ⟨n - 2240, by omega⟩
  by_cases h2400 : n < 2560
  · exact (show 2400 + (n-2400) = n by omega) ▸ sameNormAt2400 ⟨n - 2400, by omega⟩
  by_cases h2560 : n < 2720
  · exact (show 2560 + (n-2560) = n by omega) ▸ sameNormAt2560 ⟨n - 2560, by omega⟩
  by_cases h2720 : n < 2880
  · exact (show 2720 + (n-2720) = n by omega) ▸ sameNormAt2720 ⟨n - 2720, by omega⟩
  by_cases h2880 : n < 3040
  · exact (show 2880 + (n-2880) = n by omega) ▸ sameNormAt2880 ⟨n - 2880, by omega⟩
  by_cases h3040 : n < 3200
  · exact (show 3040 + (n-3040) = n by omega) ▸ sameNormAt3040 ⟨n - 3040, by omega⟩
  by_cases h3200 : n < 3360
  · exact (show 3200 + (n-3200) = n by omega) ▸ sameNormAt3200 ⟨n - 3200, by omega⟩
  by_cases h3360 : n < 3520
  · exact (show 3360 + (n-3360) = n by omega) ▸ sameNormAt3360 ⟨n - 3360, by omega⟩
  by_cases h3520 : n < 3680
  · exact (show 3520 + (n-3520) = n by omega) ▸ sameNormAt3520 ⟨n - 3520, by omega⟩
  exact (show 3680 + (n-3680) = n by omega) ▸ sameNormAt3680 ⟨n - 3680, by omega⟩
private lemma sameNormFrom3840 (n : ℕ) (lo : 3840 ≤ n) (hi : n < 5760) : at361 n := by
  by_cases h3840 : n < 4000
  · exact (show 3840 + (n-3840) = n by omega) ▸ sameNormAt3840 ⟨n - 3840, by omega⟩
  by_cases h4000 : n < 4160
  · exact (show 4000 + (n-4000) = n by omega) ▸ sameNormAt4000 ⟨n - 4000, by omega⟩
  by_cases h4160 : n < 4320
  · exact (show 4160 + (n-4160) = n by omega) ▸ sameNormAt4160 ⟨n - 4160, by omega⟩
  by_cases h4320 : n < 4480
  · exact (show 4320 + (n-4320) = n by omega) ▸ sameNormAt4320 ⟨n - 4320, by omega⟩
  by_cases h4480 : n < 4640
  · exact (show 4480 + (n-4480) = n by omega) ▸ sameNormAt4480 ⟨n - 4480, by omega⟩
  by_cases h4640 : n < 4800
  · exact (show 4640 + (n-4640) = n by omega) ▸ sameNormAt4640 ⟨n - 4640, by omega⟩
  by_cases h4800 : n < 4960
  · exact (show 4800 + (n-4800) = n by omega) ▸ sameNormAt4800 ⟨n - 4800, by omega⟩
  by_cases h4960 : n < 5120
  · exact (show 4960 + (n-4960) = n by omega) ▸ sameNormAt4960 ⟨n - 4960, by omega⟩
  by_cases h5120 : n < 5280
  · exact (show 5120 + (n-5120) = n by omega) ▸ sameNormAt5120 ⟨n - 5120, by omega⟩
  by_cases h5280 : n < 5440
  · exact (show 5280 + (n-5280) = n by omega) ▸ sameNormAt5280 ⟨n - 5280, by omega⟩
  by_cases h5440 : n < 5600
  · exact (show 5440 + (n-5440) = n by omega) ▸ sameNormAt5440 ⟨n - 5440, by omega⟩
  exact (show 5600 + (n-5600) = n by omega) ▸ sameNormAt5600 ⟨n - 5600, by omega⟩
private lemma sameNormFrom5760 (n : ℕ) (lo : 5760 ≤ n) (hi : n < 7225) : at361 n := by
  by_cases h5760 : n < 5920
  · exact (show 5760 + (n-5760) = n by omega) ▸ sameNormAt5760 ⟨n - 5760, by omega⟩
  by_cases h5920 : n < 6080
  · exact (show 5920 + (n-5920) = n by omega) ▸ sameNormAt5920 ⟨n - 5920, by omega⟩
  by_cases h6080 : n < 6240
  · exact (show 6080 + (n-6080) = n by omega) ▸ sameNormAt6080 ⟨n - 6080, by omega⟩
  by_cases h6240 : n < 6400
  · exact (show 6240 + (n-6240) = n by omega) ▸ sameNormAt6240 ⟨n - 6240, by omega⟩
  by_cases h6400 : n < 6560
  · exact (show 6400 + (n-6400) = n by omega) ▸ sameNormAt6400 ⟨n - 6400, by omega⟩
  by_cases h6560 : n < 6720
  · exact (show 6560 + (n-6560) = n by omega) ▸ sameNormAt6560 ⟨n - 6560, by omega⟩
  by_cases h6720 : n < 6880
  · exact (show 6720 + (n-6720) = n by omega) ▸ sameNormAt6720 ⟨n - 6720, by omega⟩
  by_cases h6880 : n < 7040
  · exact (show 6880 + (n-6880) = n by omega) ▸ sameNormAt6880 ⟨n - 6880, by omega⟩
  by_cases h7040 : n < 7200
  · exact (show 7040 + (n-7040) = n by omega) ▸ sameNormAt7040 ⟨n - 7040, by omega⟩
  exact (show 7200 + (n-7200) = n by omega) ▸ sameNormAt7200 ⟨n - 7200, by omega⟩
private lemma sameNorm (n : ℕ) (lo : 0 ≤ n) (hi : n < 7225) : at361 n := by
  by_cases h0 : n < 1920
  · exact sameNormFrom0 n (by omega) (by omega)
  by_cases h1920 : n < 3840
  · exact sameNormFrom1920 n (by omega) (by omega)
  by_cases h3840 : n < 5760
  · exact sameNormFrom3840 n (by omega) (by omega)
  exact sameNormFrom5760 n (by omega) (by omega)
private lemma split361 (z : E) (h : n z = 361) :
    (z ∈ layer 4 ↔ z ∈ others) ∧ (z ∈ layer 5 ↔ z ∈ nineteen) ∧ (z ∈ nineteen ∨ z ∈ others) := by
  have nz : z ≠ 0 := by rintro rfl; exact (by decide : n 0 ≠ 361) h
  obtain ⟨i,rfl⟩ := gridAll z (limit _ nz (by rw [h]; decide))
  have t := sameNorm i.val (Nat.zero_le _) i.isLt
  unfold at361 at t; simp only [Fin.ofNat_eq_cast,Fin.cast_val_eq_self] at t
  obtain ⟨u,v,w⟩ := t h
  exact ⟨(new_iff (4:K) i).symm.trans v.symm,(new_iff (5:K) i).symm.trans u.symm,w⟩
private def nums0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,2,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def nums1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,2,5,4,2,
    4,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def nums2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,4,8,9,6,6,6,6,
    6,6,6,9,8,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def nums3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,8,9,12,17,18,13,12,12,
    12,10,8,6,8,10,12,12,12,13,18,17,12,9,8,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0]
private def nums4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,16,18,20,26,27,
    26,29,30,25,22,20,18,18,18,
    18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,20,22,25,30,29,26,27,26,20,18,16,8,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def nums5 : Array ℕ := #[0,0,0,8,16,18,20,26,27,26,29,30,37,44,45,46,53,54,53,56,57,
    48,41,38,37,36,36,36,36,36,
    36,36,36,32,30,30,30,28,26,24,24,24,22,24,24,24,26,28,30,30,30,32,36,36,36,36,36,36,
    36,36,37,38,41,48,57,56,53,54,53,46,45,44,37,30,29,26,27,26,20,18,16,8,0,0,0]
private def nums : K → Array ℕ := ![nums0, nums1, nums2, nums3, nums4, nums5]
private def rowMass (k : K) (i : Fin 85) : ℕ :=
  ∑ j : Fin 85, if newAt k (finProdFinEquiv (i,j)) then 1 else 0
private def massTest (k : K) (i : Fin 85) := rowMass k i = (nums k).getD i.val 0
private instance dm (k : K) (i : Fin 85) : Decidable (massTest k i) := by
  unfold massTest; infer_instance
private lemma mass0 : ∀ k : K, massTest k 0 := by decide +kernel
private lemma mass1 : ∀ k : K, massTest k 1 := by decide +kernel
private lemma mass2 : ∀ k : K, massTest k 2 := by decide +kernel
private lemma mass3 : ∀ k : K, massTest k 3 := by decide +kernel
private lemma mass4 : ∀ k : K, massTest k 4 := by decide +kernel
private lemma mass5 : ∀ k : K, massTest k 5 := by decide +kernel
private lemma mass6 : ∀ k : K, massTest k 6 := by decide +kernel
private lemma mass7 : ∀ k : K, massTest k 7 := by decide +kernel
private lemma mass8 : ∀ k : K, massTest k 8 := by decide +kernel
private lemma mass9 : ∀ k : K, massTest k 9 := by decide +kernel
private lemma mass10 : ∀ k : K, massTest k 10 := by decide +kernel
private lemma mass11 : ∀ k : K, massTest k 11 := by decide +kernel
private lemma mass12 : ∀ k : K, massTest k 12 := by decide +kernel
private lemma mass13 : ∀ k : K, massTest k 13 := by decide +kernel
private lemma mass14 : ∀ k : K, massTest k 14 := by decide +kernel
private lemma mass15 : ∀ k : K, massTest k 15 := by decide +kernel
private lemma mass16 : ∀ k : K, massTest k 16 := by decide +kernel
private lemma mass17 : ∀ k : K, massTest k 17 := by decide +kernel
private lemma mass18 : ∀ k : K, massTest k 18 := by decide +kernel
private lemma mass19 : ∀ k : K, massTest k 19 := by decide +kernel
private lemma mass20 : ∀ k : K, massTest k 20 := by decide +kernel
private lemma mass21 : ∀ k : K, massTest k 21 := by decide +kernel
private lemma mass22 : ∀ k : K, massTest k 22 := by decide +kernel
private lemma mass23 : ∀ k : K, massTest k 23 := by decide +kernel
private lemma mass24 : ∀ k : K, massTest k 24 := by decide +kernel
private lemma mass25 : ∀ k : K, massTest k 25 := by decide +kernel
private lemma mass26 : ∀ k : K, massTest k 26 := by decide +kernel
private lemma mass27 : ∀ k : K, massTest k 27 := by decide +kernel
private lemma mass28 : ∀ k : K, massTest k 28 := by decide +kernel
private lemma mass29 : ∀ k : K, massTest k 29 := by decide +kernel
private lemma mass30 : ∀ k : K, massTest k 30 := by decide +kernel
private lemma mass31 : ∀ k : K, massTest k 31 := by decide +kernel
private lemma mass32 : ∀ k : K, massTest k 32 := by decide +kernel
private lemma mass33 : ∀ k : K, massTest k 33 := by decide +kernel
private lemma mass34 : ∀ k : K, massTest k 34 := by decide +kernel
private lemma mass35 : ∀ k : K, massTest k 35 := by decide +kernel
private lemma mass36 : ∀ k : K, massTest k 36 := by decide +kernel
private lemma mass37 : ∀ k : K, massTest k 37 := by decide +kernel
private lemma mass38 : ∀ k : K, massTest k 38 := by decide +kernel
private lemma mass39 : ∀ k : K, massTest k 39 := by decide +kernel
private lemma mass40 : ∀ k : K, massTest k 40 := by decide +kernel
private lemma mass41 : ∀ k : K, massTest k 41 := by decide +kernel
private lemma mass42 : ∀ k : K, massTest k 42 := by decide +kernel
private lemma mass43 : ∀ k : K, massTest k 43 := by decide +kernel
private lemma mass44 : ∀ k : K, massTest k 44 := by decide +kernel
private lemma mass45 : ∀ k : K, massTest k 45 := by decide +kernel
private lemma mass46 : ∀ k : K, massTest k 46 := by decide +kernel
private lemma mass47 : ∀ k : K, massTest k 47 := by decide +kernel
private lemma mass48 : ∀ k : K, massTest k 48 := by decide +kernel
private lemma mass49 : ∀ k : K, massTest k 49 := by decide +kernel
private lemma mass50 : ∀ k : K, massTest k 50 := by decide +kernel
private lemma mass51 : ∀ k : K, massTest k 51 := by decide +kernel
private lemma mass52 : ∀ k : K, massTest k 52 := by decide +kernel
private lemma mass53 : ∀ k : K, massTest k 53 := by decide +kernel
private lemma mass54 : ∀ k : K, massTest k 54 := by decide +kernel
private lemma mass55 : ∀ k : K, massTest k 55 := by decide +kernel
private lemma mass56 : ∀ k : K, massTest k 56 := by decide +kernel
private lemma mass57 : ∀ k : K, massTest k 57 := by decide +kernel
private lemma mass58 : ∀ k : K, massTest k 58 := by decide +kernel
private lemma mass59 : ∀ k : K, massTest k 59 := by decide +kernel
private lemma mass60 : ∀ k : K, massTest k 60 := by decide +kernel
private lemma mass61 : ∀ k : K, massTest k 61 := by decide +kernel
private lemma mass62 : ∀ k : K, massTest k 62 := by decide +kernel
private lemma mass63 : ∀ k : K, massTest k 63 := by decide +kernel
private lemma mass64 : ∀ k : K, massTest k 64 := by decide +kernel
private lemma mass65 : ∀ k : K, massTest k 65 := by decide +kernel
private lemma mass66 : ∀ k : K, massTest k 66 := by decide +kernel
private lemma mass67 : ∀ k : K, massTest k 67 := by decide +kernel
private lemma mass68 : ∀ k : K, massTest k 68 := by decide +kernel
private lemma mass69 : ∀ k : K, massTest k 69 := by decide +kernel
private lemma mass70 : ∀ k : K, massTest k 70 := by decide +kernel
private lemma mass71 : ∀ k : K, massTest k 71 := by decide +kernel
private lemma mass72 : ∀ k : K, massTest k 72 := by decide +kernel
private lemma mass73 : ∀ k : K, massTest k 73 := by decide +kernel
private lemma mass74 : ∀ k : K, massTest k 74 := by decide +kernel
private lemma mass75 : ∀ k : K, massTest k 75 := by decide +kernel
private lemma mass76 : ∀ k : K, massTest k 76 := by decide +kernel
private lemma mass77 : ∀ k : K, massTest k 77 := by decide +kernel
private lemma mass78 : ∀ k : K, massTest k 78 := by decide +kernel
private lemma mass79 : ∀ k : K, massTest k 79 := by decide +kernel
private lemma mass80 : ∀ k : K, massTest k 80 := by decide +kernel
private lemma mass81 : ∀ k : K, massTest k 81 := by decide +kernel
private lemma mass82 : ∀ k : K, massTest k 82 := by decide +kernel
private lemma mass83 : ∀ k : K, massTest k 83 := by decide +kernel
private lemma mass84 : ∀ k : K, massTest k 84 := by decide +kernel
set_option maxHeartbeats 2000000 in
-- Assemble the 85 separate counts of each horizontal coordinate.
private lemma getMass (k : K) (i : Fin 85) : rowMass k i = (nums k).getD i.val 0 := by
  fin_cases i
  · exact mass0 k
  · exact mass1 k
  · exact mass2 k
  · exact mass3 k
  · exact mass4 k
  · exact mass5 k
  · exact mass6 k
  · exact mass7 k
  · exact mass8 k
  · exact mass9 k
  · exact mass10 k
  · exact mass11 k
  · exact mass12 k
  · exact mass13 k
  · exact mass14 k
  · exact mass15 k
  · exact mass16 k
  · exact mass17 k
  · exact mass18 k
  · exact mass19 k
  · exact mass20 k
  · exact mass21 k
  · exact mass22 k
  · exact mass23 k
  · exact mass24 k
  · exact mass25 k
  · exact mass26 k
  · exact mass27 k
  · exact mass28 k
  · exact mass29 k
  · exact mass30 k
  · exact mass31 k
  · exact mass32 k
  · exact mass33 k
  · exact mass34 k
  · exact mass35 k
  · exact mass36 k
  · exact mass37 k
  · exact mass38 k
  · exact mass39 k
  · exact mass40 k
  · exact mass41 k
  · exact mass42 k
  · exact mass43 k
  · exact mass44 k
  · exact mass45 k
  · exact mass46 k
  · exact mass47 k
  · exact mass48 k
  · exact mass49 k
  · exact mass50 k
  · exact mass51 k
  · exact mass52 k
  · exact mass53 k
  · exact mass54 k
  · exact mass55 k
  · exact mass56 k
  · exact mass57 k
  · exact mass58 k
  · exact mass59 k
  · exact mass60 k
  · exact mass61 k
  · exact mass62 k
  · exact mass63 k
  · exact mass64 k
  · exact mass65 k
  · exact mass66 k
  · exact mass67 k
  · exact mass68 k
  · exact mass69 k
  · exact mass70 k
  · exact mass71 k
  · exact mass72 k
  · exact mass73 k
  · exact mass74 k
  · exact mass75 k
  · exact mass76 k
  · exact mass77 k
  · exact mass78 k
  · exact mass79 k
  · exact mass80 k
  · exact mass81 k
  · exact mass82 k
  · exact mass83 k
  · exact mass84 k
private lemma testCard (k : K) : (univ.filter (fun i : G => newAt k i=true)).card=count k := by
  rw [Finset.card_filter]
  let g (i : G) : ℕ := if newAt k i then 1 else 0
  change ∑ i : G, g i = _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 85) (n := 85)) g,Fintype.sum_prod_type]
  change ∑ i : Fin 85, rowMass k i = _; simp_rw [getMass]
  exact (by decide +kernel : ∀ k : K, (∑ j : Fin 85, (nums k).getD j.val 0)=count k) k
end LenstraEisen
open LenstraEisen Finset

set_option maxRecDepth 40000 in
-- Count the points in each new layer on the enclosing 85 by 85 grid.
/-- **The first six Motzkin layers of the Eisenstein integers.**
Let $\rho=(-1+\sqrt{-3})/2$, so that $\rho^2+\rho+1=0$; the Eisenstein integers $a+b\rho$
($a,b\in\mathbb Z$) have norm $a^2-ab+b^2$. Put $A_0=\{0\}$ and let $A_{k+1}$ be $A_k$ together
with every nonzero $\beta$ such that each residue class modulo $\beta$ contains an element of
$A_k$. For $k=0,\dots,5$, the Motzkin layer $A_{k+1}\setminus A_k$ has $6,24,84,276,876,2712$
elements; the least norms are $1,3,9,27,81,243$ and the greatest are $1,7,31,112,373,1183$.
For an element of norm $361$, the theorem gives two alternatives: it is in layer $5$ exactly
when associated to $19$, or in layer $4$ exactly when associated to $21+5\rho$ or its
conjugate $16-5\rho$. The two disjoint sets of associates have sizes six and twelve.
That all these associates have norm $361$ follows separately by evaluating the norm of the
three representatives and using invariance under units. Likewise, layer $0$ consists of the
units because covering all residue classes with zero is equivalent to dividing one.

Source: H. W. Lenstra, Jr., *Euclidean Number Fields 3*, Math. Intelligencer 2 (1980),
[(3)–(4), pp. 99–100, and Fig. 3](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1980f/art.pdf#page=2).
Lenstra gives the Motzkin construction and illustrates the Eisenstein case. The exact layer
sizes, extrema and the distinction at norm $361$ are derived here. -/
public theorem the_first_six_motzkin_layers_of_the_eisenstein_integers :
    (∀ k : K, Nat.card (layer k.val) = count k ∧
      (∀ z ∈ layer k.val, least k ≤ n z ∧ n z ≤ greatest k) ∧
      (∃ z ∈ layer k.val, n z = least k) ∧ (∃ z ∈ layer k.val, n z = greatest k)) ∧
    nineteen.card = 6 ∧ others.card = 12 ∧ Disjoint nineteen others ∧
    (∀ z : E, z∈nineteen ↔ associate ⟨19,0⟩ z) ∧
    (∀ z : E, z∈others ↔ associate ⟨21,5⟩ z ∨ associate ⟨16,-5⟩ z) ∧
    ∀ z : E, n z = 361 →
      (z ∈ layer 4 ↔ z ∈ others) ∧ (z ∈ layer 5 ↔ z ∈ nineteen) ∧ (z ∈ nineteen ∨ z ∈ others) := by
  refine ⟨fun k => ?_,by decide +kernel,by decide +kernel,by decide +kernel,sixImages 19 0,
    fun z => by
      simp [others,sixImages],split361⟩
  refine ⟨?_,fun z hz => mathBounds k ⟨z,hz⟩,?_,?_⟩
  · rw [←Nat.card_congr (equivLayer k),Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact testCard k
  · obtain ⟨m,e⟩ := (by decide +kernel : ∀ k : K, newAt k (loW k) = true ∧ n (atGrid
    (loW k))=least k) k
    exact ⟨_,(new_iff ..).mp m,e⟩
  · obtain ⟨m,e⟩ := (by decide +kernel : ∀ k : K, newAt k (hiW k) = true ∧ n (atGrid
    (hiW k))=greatest k) k
    exact ⟨_,(new_iff ..).mp m,e⟩
end MetaMathlibExt
