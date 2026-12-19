/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Strictly positive representations by two coins

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 1, Theorem 1.20, p. 24.
-/

namespace MetaMathlibExt
private abbrev S (a b n : ℕ) := {z : ℤ × ℤ // 0<z.1 ∧ 0<z.2 ∧ a*z.1+b*z.2=n}
private noncomputable abbrev R (a b n : ℕ) := Nat.card (S a b n)
private lemma finiteS {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) : Finite (S a b n) := by
  have bd (s : S a b n) : s.val.1.toNat<n+1 ∧ s.val.2.toNat<n+1 := by
    obtain ⟨⟨x,y⟩,hx,hy,h⟩ := s
    change (a:ℤ)*x+b*y=n at h; change 0<x at hx; change 0<y at hy
    have A : x≤(a:ℤ)*x := by nlinarith [mul_nonneg (by omega : 0≤(a:ℤ)-1) hx.le]
    have B : y≤(b:ℤ)*y := by nlinarith [mul_nonneg (by omega : 0≤(b:ℤ)-1) hy.le]
    change x.toNat<n+1 ∧ y.toNat<n+1; omega
  let f (s : S a b n) : Fin (n+1) × Fin (n+1) := ⟨⟨_,(bd s).1⟩,⟨_,(bd s).2⟩⟩
  apply Finite.of_injective f; rintro ⟨⟨x,y⟩,hx,hy,_⟩ ⟨⟨u,v⟩,hu,hv,_⟩ he
  have H := congrArg (fun z : Fin (n+1) × Fin (n+1) ↦ (z.1.val,z.2.val)) he
  change (x.toNat,y.toNat)=(u.toNat,v.toNat) at H; obtain ⟨h₁,h₂⟩ := Prod.mk.inj H
  apply Subtype.ext; apply Prod.ext <;> dsimp at * <;> omega

private lemma same {a b n : ℕ} (hb : 0 < b) (hc : a.Coprime b) (v w : S a b n)
    (hv : v.val.1 ≤ b) (hw : w.val.1 ≤ b) : v=w := by
  obtain ⟨⟨x,y⟩,hx,_,H⟩ := v; obtain ⟨⟨u,z⟩,hu,_,G⟩ := w
  dsimp at hx hu H G hv hw
  have hd : (b:ℤ) ∣ x-u := hc.isCoprime.symm.dvd_of_dvd_mul_left ⟨z-y,by linear_combination H-G⟩
  have he := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega,by omega⟩)
  have e : x=u := by omega
  subst u; have hf : y=z := mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b:ℤ)≠0) (by linarith)
  subst z; rfl

private lemma step {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hn : 0 < n) :
    R a b (n+a*b)=R a b n+1 := by
  obtain ⟨u,v,H⟩ := hc.isCoprime
  let A : ℤ := a; let B : ℤ := b; let N : ℤ := n
  let k := (N*u-1)/B; let x := (N*u-1)%B+1
  let y := N*v+A*k+A
  have hB : 0<B := by dsimp [B]; exact_mod_cast hb
  have hA : 0<A := by dsimp [A]; exact_mod_cast ha
  have he : x+B*k=N*u := by have := Int.emod_add_mul_ediv (N*u-1) B; dsimp [x,k]; omega
  have hx : 0<x := by dsimp [x]; have := Int.emod_nonneg (N*u-1) hB.ne'; omega
  have hbnd : x≤B := by dsimp [x]; have := Int.emod_lt_of_pos (N*u-1) hB; omega
  have sum : A*x+B*y=N+A*B := by
    dsimp only [y]; change u*A+v*B=1 at H; linear_combination A*he+N*H
  have hy : 0<y := by
    by_contra! h
    have hn' : 0<N := by dsimp [N]; exact_mod_cast hn
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hbnd),mul_nonpos_of_nonneg_of_nonpos hB.le h]
  let t : S a b (n+a*b) := ⟨(x,y),hx,hy,by push_cast; exact sum⟩
  let g : Option (S a b n) → S a b (n+a*b)
    | none => t
    | some s => ⟨(s.val.1+b,s.val.2),by have := s.property.1; omega,s.property.2.1,by
        dsimp; linear_combination s.property.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_|s) (_|w) e
      · rfl
      · have ex := congrArg (fun z ↦ z.val.1) e; change x=w.val.1+b at ex
        have := w.property.1; dsimp [B] at hbnd; omega
      · have ex := congrArg (fun z ↦ z.val.1) e; change s.val.1+b=x at ex
        have := s.property.1; dsimp [B] at hbnd; omega
      · have ex := congrArg (fun z ↦ z.val.1) e; have ey := congrArg (fun z ↦ z.val.2) e
        change s.val.1+b=w.val.1+b at ex; congr 1; exact Subtype.ext (Prod.ext (by omega) ey)
    · intro s; by_cases h : s.val.1≤b
      · exact ⟨none,same hb hc _ _ hbnd h⟩
      · let w : S a b n := ⟨(s.val.1-b,s.val.2),by omega,s.property.2.1,by
          have he := s.property.2.2; push_cast at he; dsimp; linear_combination he⟩
        exact ⟨some w,Subtype.ext (Prod.ext (by dsimp [g,w]; omega) rfl)⟩
  let : Finite (S a b n) := finiteS ha hb
  let := Fintype.ofFinite (S a b n)
  rw [R,← Nat.card_congr (Equiv.ofBijective g hg),R,Nat.card_eq_fintype_card,
    Fintype.card_option,Nat.card_eq_fintype_card]

/-- **Exact period increment for strictly positive two-coin representations.**
Let $a,b$ be coprime positive integers. For $n>0$, let $R(n)$ count ordered pairs of strictly
positive integers $(x,y)$ with $ax+by=n$. Increasing $n$ by $ab$ increases this count by one.
At $kab$, for $k>0$, the count is $k-1$. At every $n>0$ it lies between
$\lfloor(n-1)/(ab)\rfloor$ and that integer plus one; in particular it is positive for $n>ab$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Theorem 1.20, p. 24. The period increment, endpoint and sharper bounds are derived here. -/
public theorem positive_two_coin_count_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    let C (n : ℕ) := Nat.card {z : ℤ × ℤ // 0<z.1 ∧ 0<z.2 ∧ a*z.1+b*z.2=n}
    (∀ n, 0<n → C (n+a*b)=C n+1) ∧ (∀ k, 0<k → C (k*(a*b))=k-1) ∧
      ∀ n, 0<n → (n-1)/(a*b)≤C n ∧ C n≤(n-1)/(a*b)+1 ∧ (a*b<n → 0<C n) := by
  have hpos := Nat.mul_pos ha hb
  have hl {n : ℕ} (hn : n ≤ a*b) (z : S a b n) : z.val.1<(b:ℤ) := by
    have H := z.property.2.2; have hh := z.property.2.1
    have h := mul_pos (by exact_mod_cast hb : (0:ℤ)<b) hh
    have hn' : (n:ℤ) ≤ (a:ℤ)*b := by exact_mod_cast hn
    exact lt_of_mul_lt_mul_left (by linarith : (a:ℤ)*z.val.1<(a:ℤ)*b) (by positivity)
  have hz : R a b (a*b)=0 := by
    let : IsEmpty (S a b (a*b)) := ⟨fun z ↦ by
      have he := z.property.2.2; push_cast at he
      have hd : (b:ℤ) ∣ z.val.1 := hc.isCoprime.symm.dvd_of_dvd_mul_left
        ⟨(a:ℤ)-z.val.2,by linear_combination he⟩
      have := hl le_rfl z; have := z.property.1
      exact absurd (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega,by omega⟩)) (by omega)⟩
    simp [R]
  refine ⟨fun _ hn ↦ step ha hb hc hn,?_,?_⟩
  · intro k hk; obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change R a b ((k+1)*(a*b))=_; clear hk; induction k with
    | zero => simpa using hz
    | succ k ih => rw [Nat.succ_mul,step ha hb hc (by positivity),ih]; omega
  · intro n; change 0<n → (n-1)/(a*b)≤R a b n ∧ R a b n≤(n-1)/(a*b)+1 ∧ (a*b<n → 0<R a b n)
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; by_cases h : n≤a*b
      · rw [Nat.div_eq_of_lt (by omega : n-1<a*b)]; refine ⟨Nat.zero_le _,?_,by omega⟩
        have inj : Function.Injective (fun _ : S a b n ↦ ()) :=
          fun x y _ ↦ same hb hc x y (hl h x).le (hl h y).le
        simpa [R] using Nat.card_le_card_of_injective _ inj
      · let m := n-a*b; have hm : 0<m := by dsimp [m]; omega
        have he : n=m+a*b := by dsimp [m]; omega
        have H := ih m (by omega) hm
        have he' : n-1=(m-1)+a*b := by omega
        rw [he',Nat.add_div_right _ hpos,he,step ha hb hc hm]; omega

end MetaMathlibExt
