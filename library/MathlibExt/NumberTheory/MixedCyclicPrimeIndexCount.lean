/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Counting prime-power-index subgroups of a finite cyclic group times the integers

Record the horizontal period, the positive generator of the vertical projection, and
one horizontal residue above that generator. This gives a triangular normal form. Its
index is the product of the two periods; for fixed periods the shear ranges over the
residues modulo the horizontal one.
-/

namespace MathlibExt.NumberTheory
open AddSubgroup

private abbrev G (q : ℕ) := ZMod q × ℤ
private def gen {q : ℕ} (t v : ℕ) (r : ℤ) : ℤ × ℤ →+ G q where
  toFun z := (↑((t:ℤ)*z.1+r*z.2),(v:ℤ)*z.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]; ring
private abbrev lattice (q t v : ℕ) (r : ℤ) := (gen (q := q) t v r).range
private lemma member {q t v : ℕ} {r x z : ℤ} (tq : t ∣ q) :
    ((x:ZMod q),z)∈lattice q t v r ↔ ∃ b : ℤ, z=v*b ∧ (t:ℤ)∣x-r*b := by
  constructor
  · rintro ⟨⟨a,b⟩,e⟩; have X := congrArg Prod.fst e; have Z := congrArg Prod.snd e
    change (((t:ℤ)*a+r*b:ℤ):ZMod q)=x at X
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp X
    have ht := (Int.natCast_dvd_natCast.mpr tq).trans h
    refine ⟨b,Z.symm,?_⟩; convert dvd_add ht (dvd_mul_right (t:ℤ) a) using 1; ring
  · rintro ⟨b,rfl,a,ha⟩; refine ⟨(a,b),?_⟩; ext
    · change (((t:ℤ)*a+r*b:ℤ):ZMod q)=x; congr 1; linarith
    · rfl
private def rem (n : ℕ) (h : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x%(n:ℤ)).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast h.ne'))).mpr
    (Int.emod_lt_of_pos _ (by exact_mod_cast h))⟩
private lemma decomp (n : ℕ) (h : 0 < n) (x : ℤ) :
    (((rem n h x).val:ℕ):ℤ)+n*(x/n)=x := by
  dsimp only [rem]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast h.ne'))]
  exact Int.emod_add_mul_ediv ..
private lemma uniqueFin {n : ℕ} (i j : Fin n) (h : (n : ℤ) ∣ (i.val : ℤ) - j.val) : i = j := by
  have e := Int.modEq_iff_dvd.mpr h
  change (j.val:ℤ)%n=(i.val:ℤ)%n at e
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at e
  exact Fin.ext (by exact_mod_cast e.symm)
private lemma indexL {q t v : ℕ} (ht : 0 < t) (hv : 0 < v) (tq : t ∣ q) (r : ℤ) :
    (lattice q t v r).index=t*v := by
  classical
  let L := lattice q t v r
  let f : Fin t × Fin v → G q ⧸ L := fun z ↦ (((z.1.val:ℤ):ZMod q),(z.2.val:ℤ))
  have equival (x y u w : ℤ) : (((x:ZMod q),y) : G q ⧸ L)=((u:ZMod q),w) ↔
      ∃ b : ℤ, y-w=v*b ∧ (t:ℤ)∣x-u-r*b := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; change ((x:ZMod q)-u,y-w)∈L ↔ _
    rw [← Int.cast_sub]; exact member tq
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h; obtain ⟨b,e,hh⟩ := (equival i.val j.val k.val l.val).mp h
    have eq := uniqueFin j l ⟨b,e⟩; subst l
    have zero : b=0 := by
      rw [sub_self] at e; exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hv.ne')
    subst b; simp only [mul_zero,sub_zero] at hh; rw [uniqueFin i k hh]
  have sur : Function.Surjective f := by
    intro y; obtain ⟨⟨z,w⟩,rfl⟩ := QuotientAddGroup.mk'_surjective L y
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
    let b := w/v; let u := x-r*b
    refine ⟨(rem t ht u,rem v hv w),
      Eq.symm ((equival x w ((rem t ht u).val:ℤ) ((rem v hv w).val:ℤ)).mpr ⟨b,?_,?_⟩)⟩
    · dsimp [b]; linarith [decomp v hv w]
    · refine ⟨u/t,?_⟩; have h := decomp t ht u; dsimp only [u] at h ⊢; linarith
  rw [index_eq_card,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),
    Nat.card_prod,Nat.card_fin,Nat.card_fin]
private lemma period (H : AddSubgroup ℤ) {k : ℕ} (hk : 0 < k) (mem : (k : ℤ) ∈ H) :
    ∃ t : ℕ, 0<t ∧ t∣k ∧ ∀ x : ℤ, x∈H ↔ (t:ℤ)∣x := by
  let I : Ideal ℤ := H.toIntSubmodule
  let d := Submodule.IsPrincipal.generator I
  have eq := Ideal.span_singleton_generator I
  have iff (x : ℤ) : x∈H ↔ (d.natAbs:ℤ)∣x := by
    rw [Int.natAbs_dvd,← Ideal.mem_span_singleton,eq]; rfl
  have dv := Int.natCast_dvd_natCast.mp ((iff _).mp mem)
  exact ⟨d.natAbs,Nat.pos_of_dvd_of_pos dv hk,dv,iff⟩
private lemma normalForm {q N : ℕ} (hq : 0 < q) (hn : 0 < N)
    (H : AddSubgroup (G q)) (idx : H.index = N) :
    ∃ (t v : ℕ) (r : Fin t), 0<t ∧ 0<v ∧ t∣q ∧ t*v=N ∧ H=lattice q t v (r.val:ℤ) := by
  let X : ℤ →+ G q := (Int.castAddHom (ZMod q)).prod 0
  let Z := AddMonoidHom.snd (ZMod q) ℤ
  obtain ⟨t,ht,tq,horiz⟩ := period (H.comap X) hq (by
    change (((q:ℤ):ZMod q),0)∈H; rw [Int.cast_natCast,ZMod.natCast_self]; exact H.zero_mem)
  have top : (N:ℤ) ∈ H.map Z := by
    refine ⟨N • ((0,1):G q),idx ▸ H.nsmul_index_mem _,?_⟩
    simp [Z]
  obtain ⟨v,hv,_,vert⟩ := period (H.map Z) hn top
  obtain ⟨⟨a,z⟩,hm,ea⟩ := (vert (v:ℤ)).mpr (dvd_refl _)
  change z=(v:ℤ) at ea; subst z
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
  let r := rem t ht k
  have horiz' (a : ℤ) : ((a:ZMod q),0)∈H ↔ (t:ℤ)∣a := horiz a
  have root : ((r.val:ZMod q),(v:ℤ))∈H := by
    have h := H.sub_mem hm ((horiz' ((t:ℤ)*(k/t))).mpr (dvd_mul_right ..))
    convert h using 1; ext
    · have e : (r.val:ℤ)=k-t*(k/t) := by linarith [decomp t ht k]
      have e' := congrArg (Int.cast : ℤ → ZMod q) e
      simpa only [Int.cast_natCast,Int.cast_sub,Prod.fst_sub] using e'
    · simp
  have eq : H=lattice q t v (r.val:ℤ) := by
    ext ⟨x,z⟩; obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x; rw [member tq]
    constructor
    · intro h; obtain ⟨b,hb⟩ := (vert z).mp ⟨_,h,rfl⟩
      refine ⟨b,hb,(horiz' _).mp ?_⟩
      convert H.sub_mem h (H.zsmul_mem root b) using 1
      ext <;> simp [hb,zsmul_eq_mul,mul_comm]
    · rintro ⟨b,rfl,hh⟩
      convert H.add_mem ((horiz' _).mpr hh) (H.zsmul_mem root b) using 1
      ext <;> simp [zsmul_eq_mul,mul_comm]
  exact ⟨t,v,r,ht,hv,tq,(indexL ht hv tq _).symm.trans (eq ▸ idx),eq⟩
private lemma horizontal {q t v : ℕ} (hv : 0 < v) (tq : t ∣ q) (r x : ℤ) :
    ((x:ZMod q),0)∈lattice q t v r ↔ (t:ℤ)∣x := by
  rw [member tq]; constructor
  · rintro ⟨b,h,hh⟩; have bz := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hv.ne')
    simpa [bz] using hh
  · intro h; exact ⟨0,by simp,by simpa using h⟩

-- The hypothesis `1 ≤ a` keeps the restriction of the source; the proof does not use it, so the
-- same argument also covers `a = 0`.
/-- **The number of prime-power-index subgroups stabilizes in a mixed cyclic group.**
Let `p` be a prime and let `a ≥ 1` and `m ≥ 0` be natural numbers. In
$\mathbb Z/p^a\mathbb Z\times\mathbb Z$, the number of additive subgroups of index $p^m$
is $1+p+\cdots+p^{\min(a,m)}$; for `m = 0` this is `1` (the whole group). This counts
subgroups, not isomorphism classes.

Source: Keith Conrad, *Counting subgroups of ℤ/pᵃℤ × ℤ/pᵇℤ*, Corollary 7, p. 4,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/countsubgpZpaZpb.pdf>.
The triangular parametrization proof is derived here. -/
public theorem mixed_cyclic_prime_index_count (p a m : ℕ) (hp : p.Prime) (_ha : 1 ≤ a) :
    {H : AddSubgroup (ZMod (p ^ a) × ℤ) | H.index = p ^ m}.ncard =
      ∑ i ∈ Finset.range (min a m+1), p ^ i := by
  classical
  let U := Σ i : Fin (min a m+1), Fin (p^i.val)
  let pow (i : ℕ) := p^i
  have ppos (i) : 0<pow i := pow_pos hp.pos _
  have leA (i : Fin (min a m+1)) : i.val≤a := by omega
  have leM (i : Fin (min a m+1)) : i.val≤m := by omega
  have dv (i : Fin (min a m+1)) : pow i.val ∣ p^a := pow_dvd_pow _ (leA i)
  let W := {H : AddSubgroup (G (p^a)) // H.index=p^m}
  let f : U → W := fun ⟨i,r⟩ ↦ ⟨lattice (p^a) (pow i.val) (pow (m-i.val)) r.val,by
    rw [indexL (ppos _) (ppos _) (dv i)]; dsimp [pow]; rw [← pow_add,Nat.add_sub_of_le (leM i)]⟩
  have inj : Function.Injective f := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    have E := congrArg Subtype.val eq
    change lattice _ _ _ _=lattice _ _ _ _ at E
    have H (x : ℤ) : (pow i.val:ℤ)∣x ↔ (pow j.val:ℤ)∣x := by
      rw [← horizontal (ppos (m-i.val)) (dv i) (r.val:ℤ),E,
        horizontal (ppos (m-j.val)) (dv j) (s.val:ℤ)]
    have t : pow i.val=pow j.val := Nat.dvd_antisymm
      (Int.natCast_dvd_natCast.mp ((H _).mpr (dvd_refl _)))
      (Int.natCast_dvd_natCast.mp ((H _).mp (dvd_refl _)))
    have ij : i=j := Fin.ext (Nat.pow_right_injective hp.two_le t); subst j
    have z : (((r.val:ℤ):ZMod (p^a)),(pow (m-i.val):ℤ))∈
        lattice _ (pow i.val) (pow (m-i.val)) s.val := by
      rw [← E]; exact (member (dv i)).mpr ⟨1,by simp,by simp⟩
    obtain ⟨b,h,hh⟩ := (member (dv i)).mp z
    have b1 : b=1 := mul_left_cancel₀
      (by exact_mod_cast (ppos (m-i.val)).ne' : (pow (m-i.val):ℤ)≠0) (by simpa using h.symm)
    have rs := uniqueFin r s (by simpa only [b1,mul_one,pow] using hh); subst s; rfl
  have sur : Function.Surjective f := by
    rintro ⟨H,hi⟩; obtain ⟨t,v,r,ht,hv,tq,tv,eq⟩ := normalForm (ppos a) (ppos m) H hi
    obtain ⟨i,ia,it⟩ := (Nat.dvd_prime_pow hp).mp tq; subst t
    have tN : p^i∣p^m := ⟨v,tv.symm⟩
    have im : i≤m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp tN
    let j : Fin (min a m+1) := ⟨i,by omega⟩
    have ev : v=p^(m-i) := Nat.eq_of_mul_eq_mul_left (ppos i)
      (by rw [tv,← pow_add,Nat.add_sub_of_le im])
    exact ⟨⟨j,r⟩,Subtype.ext (by
      change lattice (p^a) (p^i) (p^(m-i)) (r.val:ℤ)=H; rw [← ev]; exact eq.symm)⟩
  rw [Set.ncard_def]; change Nat.card W=_
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]; dsimp [U]; rw [Nat.card_sigma]
  simp only [Nat.card_fin]; exact Fin.sum_univ_eq_sum_range ..

end MathlibExt.NumberTheory
