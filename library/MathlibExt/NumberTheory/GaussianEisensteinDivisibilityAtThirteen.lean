/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace BuzzardQuartic
/-- **The Gaussian integers** $\mathbb Z[i]$. -/
public abbrev G := GaussianInt
/-- **The unit $i$** in the Gaussian integers. -/
public def ii : G := ⟨0,1⟩
/-- **The Gaussian integer $1+i$.** -/
public def lam : G := ⟨1,1⟩
/-- **A Gaussian-valued function of $n$ modulo 13**, given by its table of values at
$0,\ldots,12$; the theorem proves `chi 2 = ii` and multiplicativity modulo 13. -/
public def chi (n : ℕ) : G := (![⟨0,0⟩,⟨1,0⟩,⟨0,1⟩,⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,1⟩,⟨0,-1⟩,⟨0,-1⟩,⟨1,
    0⟩,⟨-1,0⟩,⟨0,-1⟩,⟨-1,0⟩]:Fin 13 → G) (Fin.ofNat 13 n)
/-- **The divisor sum** $a_n=\sum_{d\mid n,\,d>0}\chi(d)$. -/
public def a (n : ℕ) : G := ∑ d ∈ (Finset.range (n+1)).filter (fun d => 0<d ∧ d∣n),chi d
/-- **The squared norm** $\operatorname{re}(z)^2+\operatorname{im}(z)^2$. -/
public def norm (z : G) := z.re^2+z.im^2
/-- **The geometric sum** $\sum_{j=0}^{e}\chi(p)^j$. -/
public def geo (p e : ℕ) := ∑ j ∈ Finset.range (e+1),(chi p)^j
private def half (z : G) : G := ⟨(z.re+z.im)/2,(z.im-z.re)/2⟩
private def divides (n : ℕ) (z : G) : Bool := match n with
  | 0 => true
  | k+1 => decide ((z.re+z.im)%2=0) && divides k (half z)
private lemma exactDiv (n : ℕ) (z : G) : divides n z=true ↔ lam^n∣z := by
  induction n generalizing z with
  | zero => simp [divides]
  | succ n ih =>
    rw [divides,Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ']; constructor
    · rintro ⟨e,⟨w,hw⟩⟩; refine ⟨w,?_⟩
      have eq : z=lam*half z := by
        apply Zsqrtd.ext <;> simp [lam,half,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
      rw [eq,hw,mul_assoc]
    · rintro ⟨w,rfl⟩; rw [mul_assoc]
      have eq (t:G) : half (lam*t)=t ∧ ((lam*t).re+(lam*t).im)%2=0 := by
        rcases t with ⟨r,i⟩; constructor
        · apply Zsqrtd.ext <;> simp [lam,half,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
        · simpa [lam,Zsqrtd.re_mul,Zsqrtd.im_mul] using (show (2:ℤ)∣r+r from ⟨r,by ring⟩)
      exact ⟨(eq _).2,(eq _).1 ▸ dvd_mul_right _ _⟩
/-- **Exact divisibility test** (Boolean): $(1+i)^k$ divides $z$ and $(1+i)^{k+1}$ does not,
computed by repeated halving; the theorem proves it agrees with `depth`. -/
public def ex (k : ℕ) (z : G) := divides k z && !divides (k+1) z
private def reTabPart0 : Array ℤ := #[1,1,2,0,1,2,1,0,3,0,1,0,1,2,2,1,0,3,1,-1,2,2,0,0,0]
private def reTabPart1 : Array ℤ := #[1,4,1,2,0,1,1,2,0,2,0,1,0,2,0,1,4,0,1,3,0,1,2,0,-1]
private def reTabPart2 : Array ℤ := #[0,0,2,4,2,0,2,2,1,-2,2,0,3,0,1,4,1,0,0,2,1,0,1,2,0]
private def reTabPart3 : Array ℤ := #[-1,0,2,2,1,5,0,1,2,0,0,4,0,1,0,1,0,2,2,0,2,1,1,3,-1]
private def reTabPart4 : Array ℤ := #[0,0,0,0,4,2,2,0,1,2,2,1,2,0,0,0,3,2,0,0,0,2,2,-1,0]
private def reTabPart5 : Array ℤ := #[6,0,0,0,0,2,2,2,0,4,0,1,0,2,0,2,0,1,3,2,2,0,1,1,-2]
private def reTabPart6 : Array ℤ := #[1,0,0,2,0,0,2,2,4,0,0,5,1,-1,4,0,1,0,1,0,3,0,0,4,1]
private def reTabPart7 : Array ℤ := #[1,2,2,0,-3,0,2,4,0,2,0,0,1,4,-2,2,0,1,0,2,1,1,6,0,0]
private def reTabPart8 : Array ℤ := #[2,0,2,0,0,0,0,1,2,4,2,0,2,2,0,0,2,0,2,0,0,4,1,2,0]
private def reTabPart9 : Array ℤ := #[2,1,-2,1,0,0,0,0,3,2,1,4,0,1,2,1,1,6,0,1,0,1,0,2,0]
private def reTabPart10 : Array ℤ := #[0,3,0,0,0,1,0,0,0,-1,6,2,2,0,2,2,2,-1,2,0,1,0,2,2,1]
private def reTabPart11 : Array ℤ := #[0,0,2,3,0,1,4,0,-1,0,2,2,3,1,0,2,1,1,2,2,0,4,0,0,-2]
private def reTabPart12 : Array ℤ := #[0,2,0,1,2,0,1,2,0,-2,0,0,2,2,6,0,1,4,2,-1,4,0,0,0,0]
private def reTabPart13 : Array ℤ := #[2,2,0,0,4,1,-1,3,2,0,2,0,1,4,0,2,0,0,0,0,0,2,0,1,0]
private def reTabPart14 : Array ℤ := #[4,2,1,4,0,1,0,0,1,0,0,0,0,1,2,4,2,0,3,2,2,-2,2,0,0]
private def reTabPart15 : Array ℤ := #[0,2,8,1,-2,0,2,1,0,2,2,0,-1,0,0,0,0,4,0,2,3,1,0,4,0]
private def reTabPart16 : Array ℤ := #[1,0,1,0,5,4,0,0,1,-2,2,0,0,0,0,1,4,2,2,0,1,2,3,0,0]
private def reTabPart17 : Array ℤ := #[0,2,0,2,0,1,4,0,2,4,-1,0,4,0,0,0,0,2,2,2,0,2,1,1,-3]
private def reTabPart18 : Array ℤ := #[2,0,2,0,2,0,1,2,0,0,1,4,1,2,0,0,0,0,2,2,4,0,0,4,-1]
private def reTabPart19 : Array ℤ := #[0,6,0,1,0,1,2,0,1,0,6,1,0,2,2,0,-2,0,0,6,1,2,0,1,0]
private def reTabPart20 : Array ℤ := #[2,0,2,0,0,0,2,0,1,0,0,1,4,0,0,0,0,2,0,0,2,6,2,0,2]
private def reTabPart21 : Array ℤ := #[2,0,2,1,0,3,0,1,4,2,0,0,2,-1,-4,1,2,0,0,0,4,2,1,6,0]
private def reTabPart22 : Array ℤ := #[2,0,2,0,4,0,1,0,0,2,0,2,0,2,2,0,5,0,0,-4,0,1,4,2,0]
private def reTabPart23 : Array ℤ := #[0,1,1,2,-2,2,0,2,0,3,2,1,2,0,2,2,1,1,8,0,-1,0,0,2,0]
private def reTabPart24 : Array ℤ := #[2,0,3,1,1,0,2,0,4,0,1,0,1,2,0,0,1,0,1,-2,0,0,0,2,1]
private def reTab (n : ℕ) : ℤ := ((#[reTabPart0,reTabPart1,reTabPart2,reTabPart3,reTabPart4,
    reTabPart5,reTabPart6,
    reTabPart7,reTabPart8,reTabPart9,reTabPart10,reTabPart11,reTabPart12,reTabPart13,
    reTabPart14,reTabPart15,reTabPart16,reTabPart17,reTabPart18,reTabPart19,reTabPart20,
    reTabPart21,reTabPart22,reTabPart23,reTabPart24] : Array (Array ℤ))[n/25]!).getD (n%25) 0
private def imTabPart0 : Array ℤ := #[0,1,0,1,1,2,-1,0,0,2,-1,2,0,0,2,0,0,3,1,1,-2,0,0,0,1]
private def imTabPart1 : Array ℤ := #[1,0,1,0,4,1,1,-2,0,0,3,-1,2,0,0,1,0,0,1,3,0,-1,0,-1,1]
private def imTabPart2 : Array ℤ := #[0,1,0,4,0,0,2,2,-1,2,0,2,-3,1,1,0,1,0,0,2,1,0,-1,0,2]
private def imTabPart3 : Array ℤ := #[1,-2,2,0,1,0,2,1,2,0,0,0,0,-1,6,-1,0,2,0,2,2,1,-1,-3,0]
private def imTabPart4 : Array ℤ := #[0,0,0,0,0,2,0,4,1,2,-2,-1,0,4,0,2,0,0,0,0,-1,2,2,1,0]
private def imTabPart5 : Array ℤ := #[0,0,0,0,2,0,2,0,2,4,0,-1,0,0,2,-2,2,-1,0,2,0,-2,1,1,2]
private def imTabPart6 : Array ℤ := #[-1,0,0,-2,2,2,0,2,0,2,0,5,-1,1,0,2,-1,0,0,0,3,0,0,4,1]
private def imTabPart7 : Array ℤ := #[-1,-2,0,0,3,0,0,0,0,0,4,0,1,-4,2,0,2,-1,2,2,0,1,0,0,0]
private def imTabPart8 : Array ℤ := #[2,0,-2,0,2,0,0,0,0,4,0,2,2,2,0,0,0,2,-2,2,0,0,1,0,3]
private def imTabPart9 : Array ℤ := #[2,1,2,-1,0,-4,0,0,3,0,1,0,0,1,2,-1,-1,0,2,-1,4,1,0,2,0]
private def imTabPart10 : Array ℤ := #[0,3,0,0,0,0,0,0,-2,1,0,2,0,0,2,2,-2,1,0,8,-1,0,-2,0,1]
private def imTabPart11 : Array ℤ := #[0,0,2,3,0,-1,0,0,1,4,0,0,3,0,4,2,1,-1,-2,0,0,-4,2,0,0]
private def imTabPart12 : Array ℤ := #[0,0,0,1,2,0,-1,0,0,2,0,0,0,2,0,2,1,4,-2,1,0,0,0,5,1]
private def imTabPart13 : Array ℤ := #[0,2,0,-2,4,1,1,-3,0,2,-2,0,1,0,0,0,6,0,0,0,0,0,4,-1,2]
private def imTabPart14 : Array ℤ := #[0,0,1,0,2,1,0,0,-1,0,1,0,-2,1,0,4,0,0,3,2,-2,2,0,0,0]
private def imTabPart15 : Array ℤ := #[0,0,0,1,0,0,2,1,0,-2,0,0,1,0,4,0,0,0,2,2,3,-1,0,0,1]
private def imTabPart16 : Array ℤ := #[-1,4,1,0,5,0,-2,0,1,2,-2,0,-2,0,2,1,0,2,0,4,1,2,-3,0,0]
private def imTabPart17 : Array ℤ := #[4,-2,2,-2,0,1,0,0,2,4,1,0,0,0,0,-3,0,0,2,0,2,2,1,-1,3]
private def imTabPart18 : Array ℤ := #[0,2,-2,2,0,0,1,0,0,0,1,-4,-1,0,4,0,0,3,0,2,0,0,0,4,1]
private def imTabPart19 : Array ℤ := #[0,0,2,-1,4,-1,0,0,0,2,6,1,0,-2,0,0,2,0,2,0,1,0,4,1,0]
private def imTabPart20 : Array ℤ := #[-2,0,0,0,0,0,0,0,1,0,-2,1,4,0,0,0,-2,-2,0,0,0,6,0,2,2]
private def imTabPart21 : Array ℤ := #[2,0,-2,0,4,-3,2,1,0,2,0,0,2,-1,4,-1,0,0,0,2,0,0,1,0,2]
private def imTabPart22 : Array ℤ := #[2,0,-2,0,0,2,-1,6,0,0,0,0,0,2,2,0,-5,0,0,4,0,1,0,2,0]
private def imTabPart23 : Array ℤ := #[3,1,1,-2,2,0,4,-2,0,3,0,1,0,2,2,2,-1,-1,0,0,1,0,0,0,0]
private def imTabPart24 : Array ℤ := #[0,0,3,1,-1,0,0,2,-4,4,-1,0,1,0,4,0,1,0,-1,0,0,0,-2,0,0]
private def imTab (n : ℕ) : ℤ := ((#[imTabPart0,imTabPart1,imTabPart2,imTabPart3,imTabPart4,
    imTabPart5,imTabPart6,
    imTabPart7,imTabPart8,imTabPart9,imTabPart10,imTabPart11,imTabPart12,imTabPart13,
    imTabPart14,imTabPart15,imTabPart16,imTabPart17,imTabPart18,imTabPart19,imTabPart20,
    imTabPart21,imTabPart22,imTabPart23,imTabPart24] : Array (Array ℤ))[n/25]!).getD (n%25) 0
private def tab (n : Fin 625) : G := ⟨reTab n.val,imTab n.val⟩
set_option maxHeartbeats 1500000 in
-- The divisor sums run through all 625 indices in the interval.
private lemma valEq (i : Fin 625) : a (i.val+1)=tab i := by
  let u : Fin 25 := ⟨i.val/25,by omega⟩; let v : Fin 25 := ⟨i.val%25,Nat.mod_lt _ (by decide)⟩
  have eq : i=Fin.ofNat 625 (25*u.val+v.val) := by apply Fin.ext; dsimp [u,v,Fin.ofNat]; omega
  exact eq ▸ ((by decide +kernel : ∀ u v:Fin 25,let i:=Fin.ofNat 625 (25*u.val+v.val)
    a (i.val+1)=tab i) u v)
/-- **Table of counts**: entry $k$ is the number of $n\le625$ whose coefficient has exact order
$k$ at $1+i$, as proved in the theorem. -/
public def frequencies : Fin 7 → ℕ := ![31,135,144,87,46,16,3]
/-- **The coefficient** $a_{i+1}$, for indices $0\le i<625$. -/
public def coeff (i : Fin 625) := a (i.val+1)
/-- **Exact divisibility**: $(1+i)^k$ divides $z$ and $(1+i)^{k+1}$ does not. -/
public def depth (k : ℕ) (z : G) := lam^k∣z ∧ ¬lam^(k+1)∣z
private lemma depthIff (k : ℕ) (z : G) : depth k z ↔ ex k z=true := by
  simp only [depth,ex,Bool.and_eq_true,Bool.not_eq_true',←exactDiv]; cases divides (k+1) z <;> simp
/-- **Truncated exponent**: one less than the number of $k\in\{0,\ldots,9\}$ with $p^k\mid n$. -/
public def exponent (p n : ℕ) := ((List.range 10).filter (fun k => p^k∣n)).length-1
/-- **Product of local factors**: the product over primes $p\mid n$ of `geo p (exponent p n)`. -/
public def localProd (n : ℕ) := ∏ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p∣n),
    geo p (exponent p n)
set_option maxHeartbeats 1500000 in
-- The local products include every prime divisor at all 625 indices.
private lemma productEq (n : Fin 625) : coeff n=localProd (n.val+1) := by
  rw [coeff,valEq]; let u : Fin 25:=⟨n.val/25,by omega⟩
  let v : Fin 25:=⟨n.val%25,Nat.mod_lt _ (by decide)⟩
  have eq : n=Fin.ofNat 625 (25*u.val+v.val) := by apply Fin.ext; dsimp [u,v,Fin.ofNat]; omega
  exact eq ▸ ((by decide +kernel : ∀ u v:Fin 25,let i:=Fin.ofNat 625 (25*u.val+v.val)
    tab i=localProd (i.val+1)) u v)
/-- **The geometric sum** $\sum_{j=0}^{e}z^j$ in the Gaussian integers. -/
public def primeFactor (z : G) (e : ℕ) := ∑ j ∈ Finset.range (e+1),z^j
private lemma trig (e : Fin 10) : primeFactor 0 e.val=1 ∧
    (primeFactor (-1) e.val=0 ↔ e.val%2=1) ∧
    (∀ b:Bool,let z:=if b then ii else -ii
      (primeFactor z e.val=0 ↔ e.val%4=3) ∧
      (primeFactor z e.val≠0 → depth (if e.val%4=1 then 1 else 0) (primeFactor z e.val))) ∧
    depth (2*((e.val+1).gcd 16).log2) (primeFactor 1 e.val) := by
  simp_rw [depthIff]; revert e
  decide +kernel
end BuzzardQuartic
open BuzzardQuartic

/-- **Gaussian divisibility of a quartic Eisenstein series at level thirteen.**
Let $\psi$ be the quartic character modulo 13 with $\psi(2)=i$, zero on multiples of 13.
For $a_n=\sum_{d\mid n}\psi(d)$ the constant term is $-\sum_{j=0}^{12}j\psi(j)/26=(1+i)/2$.
Among $1\le n\le625$ there are 163 zero coefficients. The nonzero ones of exact order
$0,1,2,3,4,5,6$ at $1+i$ occur $31,135,144,87,46,16,3$ times. At order six they are
$a_{270}=8i$, $a_{378}=a_{594}=8$. The maximum squared norm is 72, attained only at
486 and 522, where the value is $6+6i$. The local factors are geometric sums: at
$\psi(p)=-1$ they vanish for odd exponents, and at $\psi(p)=\pm i$ they vanish exactly
for exponents congruent to 3 modulo 4. At $\psi(p)=1$ their order is $2v_2(e+1)$.

Source: Kevin Buzzard, *Weight one Eisenstein series*, note dated April 26, 2012,
[pp. 1–2](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/weight_one_eisenstein_series.pdf#page=1),
for the weight one Eisenstein series and its constant term. The coefficient census, the orders at
$1+i$ and the rules for the local factors are derived here. -/
public theorem gaussian_divisibility_of_a_quartic_eisenstein_series_at_level_thirteen :
    chi 2=ii ∧ (∀ a b:Fin 13,chi (a.val*b.val)=chi a.val*chi b.val) ∧
    (∑ j:Fin 13,(j.val:G)*chi j.val)=⟨-13,-13⟩ ∧
    (∀ n:Fin 625,coeff n=localProd (n.val+1)) ∧
    (Finset.univ.filter fun n:Fin 625 => coeff n=0).card=163 ∧
    (∀ k:Fin 7,(Finset.univ.filter fun n:Fin 625 => ex k.val (coeff n)).card=frequencies k) ∧
    (∀ k z,depth k z ↔ ex k z=true) ∧
    (∀ n:Fin 625,depth 6 (coeff n) ↔ n.val+1=270 ∨ n.val+1=378 ∨ n.val+1=594) ∧
    (a 270,a 378,a 594)=(⟨0,8⟩,8,8) ∧
    (∀ n:Fin 625,norm (coeff n)≤72 ∧ (norm (coeff n)=72 ↔ n.val+1=486 ∨ n.val+1=522)) ∧
    a 486=⟨6,6⟩ ∧ a 522=⟨6,6⟩ ∧
    (∀ e:Fin 10,primeFactor 0 e.val=1 ∧ (primeFactor (-1) e.val=0 ↔ e.val%2=1) ∧
      (∀ b:Bool,let z:=if b then ii else -ii
        (primeFactor z e.val=0 ↔ e.val%4=3) ∧ (primeFactor z e.val≠0 → depth
          (if e.val%4=1 then 1 else 0) (primeFactor z e.val))) ∧
      depth (2*((e.val+1).gcd 16).log2) (primeFactor 1 e.val)) := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,productEq,?_,?_,depthIff,?_,
    by decide +kernel,?_,by decide +kernel,by decide +kernel,trig⟩
  all_goals simp only [coeff,valEq,depthIff]; decide +kernel
end MetaMathlibExt
