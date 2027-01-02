/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CornacchiaCertificate

private def fast (p a n : ℕ) : ℕ :=
  if n=0 then 1 else
    let u := fast p a (n/2)
    (u*u*(if n%2=0 then 1 else a))%p
termination_by n
private lemma sound (p a n : ℕ) [NeZero p] : ((fast p a n : ℕ) : ZMod p)=(a:ZMod p)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [fast]; split <;> rename_i h
    · simp [h]
    · have I := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))
      have eq : n = n/2+n/2+n%2 := by omega
      conv_rhs => rw [eq,pow_add,pow_add]
      by_cases e : n%2=0
      · simp [e,I]
      · simp [I,show n%2=1 by omega]
private lemma ofFactors {p a : ℕ} [NeZero p] (l : List ℕ)
    (hl : l.prod = p - 1) (prim : ∀ q ∈ l, Nat.Prime q)
    (one : ((fast p a (p - 1) : ℕ) : ZMod p) = 1)
    (test : ∀ q ∈ l, ((fast p a ((p - 1) / q) : ℕ) : ZMod p) ≠ 1) : p.Prime := by
  apply lucas_primality p a (sound p a (p - 1) ▸ one)
  intro q hq hd; rw [←sound]; apply test
  rw [←hl] at hd
  clear hl one test
  induction l with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons x xs ih =>
    rcases hq.dvd_mul.mp (show q∣x*xs.prod from hd) with d|d
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (prim x (by simp))).mp d))
    · exact List.mem_cons_of_mem x (ih (fun y hy => prim y (List.mem_cons_of_mem x hy)) d)
private lemma p2141 : Nat.Prime 2141 := by
  apply ofFactors (a:=2) [2, 2, 5, 107] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p2699 : Nat.Prime 2699 := by
  apply ofFactors (a:=2) [2, 19, 71] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private lemma p3359 : Nat.Prime 3359 := by
  apply ofFactors (a:=11) [2, 23, 73] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private lemma p9397 : Nat.Prime 9397 := by
  apply ofFactors (a:=2) [2, 2, 3, 3, 3, 3, 29] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p9857 : Nat.Prime 9857 := by
  apply ofFactors (a:=5) [2, 2, 2, 2, 2, 2, 2, 7, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p32257 : Nat.Prime 32257 := by
  apply ofFactors (a:=15) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7]
    (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p15786961 : Nat.Prime 15786961 := by
  apply ofFactors (a:=13) [2, 2, 2, 2, 3, 5, 7, 9397] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p9397 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p67599767003 : Nat.Prime 67599767003 := by
  apply ofFactors (a:=2) [2, 2141, 15786961] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2141 | exact p15786961 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private lemma p8581666150511 : Nat.Prime 8581666150511 := by
  apply ofFactors (a:=11) [2, 5, 2699, 9857, 32257] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2699 | exact p9857 | exact p32257 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p123707573615491 : Nat.Prime 123707573615491 := by
  apply ofFactors (a:=2) [2, 3, 5, 61, 67599767003] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p67599767003 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma p229374624355487716489 : Nat.Prime 229374624355487716489 := by
  apply ofFactors (a:=11) [2, 2, 2, 3, 23, 3359, 123707573615491]
    (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p3359 | exact p123707573615491 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma primeP : Nat.Prime 31415926535897932384626433832795028841 := by
  apply ofFactors (a:=17) [2, 2, 2, 3, 5, 7, 19, 8581666150511, 229374624355487716489]
    (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p8581666150511 | exact p229374624355487716489 | decide
  · intro v h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private abbrev P : ℤ := 31415926535897932384626433832795028841
private abbrev A : ℤ := 4223562448517994405
private abbrev B : ℤ := 3684758713859920604
private abbrev r : ℤ := 6284416675421676223778832279132862108
private def lat (x y : ℤ) := P∣x-r*y
private def lin (u v : ℤ) := (A*u-B*v,B*u+A*v)
private lemma coord (x y : ℤ) : lat x y ↔ ∃! z : ℤ × ℤ,lin z.1 z.2=(x,y) := by
  have H : A^2+B^2=P := by decide +kernel
  have ab : P∣A-r*B := by decide +kernel
  have ba : P∣-B-r*A := by decide +kernel
  constructor
  · rintro ⟨t,ht⟩; let a : ℤ := -737096169353031347; let b : ℤ := -844878035057215784
    let u := A*t-b*y; let v := -B*t+a*y
    have hx : A*u-B*v=x := by dsimp [u,v]; dsimp [a,b,P,A,B,r] at ht ⊢; omega
    have hy : B*u+A*v=y := by dsimp [u,v]; dsimp [a,b,P,A,B,r]; ring
    refine ⟨(u,v),Prod.ext hx hy,?_⟩; rintro ⟨j,k⟩ h
    have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
    change A*j-B*k=x at h₁; change B*j+A*k=y at h₂; apply Prod.ext
    · change j=u; apply mul_left_cancel₀ (by decide : P≠0)
      linear_combination (norm := (dsimp [P,A,B]; ring)) A*(h₁-hx)+B*(h₂-hy)
    · change k=v; apply mul_left_cancel₀ (by decide : P≠0)
      linear_combination (norm := (dsimp [P,A,B]; ring)) A*(h₂-hy)-B*(h₁-hx)
  · rintro ⟨⟨u,v⟩,h,_⟩; obtain ⟨a,ha⟩ := ab; obtain ⟨b,hb⟩ := ba
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    change A*u-B*v=x at hx; change B*u+A*v=y at hy
    use a*u+b*v; rw [←hx,←hy]; linear_combination u*ha+v*hb
private lemma norm (u v : ℤ) : (lin u v).1^2+(lin u v).2^2=P*(u^2+v^2) := by dsimp [lin,P,A,B]; ring
private lemma shortest (x y : ℤ) (h : lat x y) (nz : (x, y) ≠ (0, 0)) :
    P≤x^2+y^2 ∧ (x^2+y^2=P ↔ (x,y) ∈ ({(A,B),(-A,-B),(-B,A),(B,-A)}:Finset (ℤ × ℤ))) := by
  obtain ⟨⟨u,v⟩,he,_⟩ := (coord ..).mp h; have n := norm u v; rw [he] at n
  have pl : 0<u^2+v^2 := by
    by_contra! nn
    have U : u=0 := by nlinarith only [nn,sq_nonneg v,sq_nonneg u]
    have V : v=0 := by nlinarith only [nn,sq_nonneg v,sq_nonneg u]
    exact nz (he.symm.trans (by rw [U,V]; decide +kernel))
  refine ⟨by nlinarith only [n,mul_nonneg (by decide : 0≤P) (show 0≤u^2+v^2-1 by omega)],?_⟩
  constructor
  · intro eq
    have tmp : P*1=P*(u^2+v^2) := by simpa [eq] using n
    have one := (mul_left_cancel₀ (by decide : P≠0) tmp).symm
    have bound (i j : ℤ) (h : i^2+j^2=1) : -1 ≤ i ∧ i ≤ 1 := by
      have e : |i| ^ 2 ≤ (1:ℤ)^2 := by rw [sq_abs]; nlinarith only [h,sq_nonneg j]
      exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤1)).mp e)
    have U := bound u v one; have V := bound v u (by linarith only [one])
    obtain ⟨h₁,h₂⟩ := U; obtain ⟨h₃,h₄⟩ := V; rw [←he]
    interval_cases u <;> interval_cases v <;> first | decide +kernel | omega
  · intro H; simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
/-- Return the first consecutive pair $(a,b)$ in the Euclidean descent from $(x,y)$
with $b=0$ or $b^2<n$. -/
@[expose] public def stop (n x y : ℕ) : ℕ × ℕ :=
  if _h : 0<y ∧ n≤y^2 then stop n y (x%y) else (x,y)
termination_by y
decreasing_by exact Nat.mod_lt _ _h.1

end CornacchiaCertificate

open CornacchiaCertificate in
/-- **A Cornacchia lattice certificate for Elkies’ 38-digit prime.**
The prime 31415926535897932384626433832795028841 is the sum of the squares of
A=4223562448517994405 and B=3684758713859920604. With r=6284416675421676223778832279132862108,
r² is minus one modulo the prime and A is congruent to rB. The lattice of pairs satisfying
x≡ry has orthogonal integral basis (A,B),(−B,A). Its least nonzero squared length is the prime,
and the only minimizers are the signed basis vectors. Starting with the prime and r, the first
Euclidean remainder below its square root is A, preceded by 7908321162377915009.

Source: Noam Elkies, *Computational Techniques in Number Theory and Algebraic Geometry*, [September 1, 2021](https://people.math.harvard.edu/~elkies/M263.21/index.html#sep01).
The root, Euclidean certificate and full lattice description are deductions from the example. -/
public theorem a_cornacchia_lattice_certificate_for_elkies_38_digit_prime :
    let p : ℕ := 31415926535897932384626433832795028841
    let A : ℤ := 4223562448517994405; let B : ℤ := 3684758713859920604
    let r : ℕ := 6284416675421676223778832279132862108
    p.Prime ∧ A^2+B^2=(p:ℤ) ∧ (p:ℤ)∣((r:ℤ)^2+1) ∧ (p:ℤ)∣(A-r*B) ∧
    (∀ x y : ℤ, (p:ℤ)∣(x-r*y) ↔ ∃! z : ℤ × ℤ,(A*z.1-B*z.2,B*z.1+A*z.2)=(x,y)) ∧
    (∀ x y : ℤ,(p:ℤ)∣(x-r*y) → (x,y)≠(0,0) → (p:ℤ)≤x^2+y^2 ∧
      (x^2+y^2=(p:ℤ) ↔ (x,y) ∈ ({(A,B),(-A,-B),(-B,A),(B,-A)}:Finset (ℤ × ℤ)))) ∧
    stop p p r=(7908321162377915009,4223562448517994405) :=
  ⟨primeP,by decide +kernel,by decide +kernel,by decide +kernel,
    coord,shortest,by decide +kernel⟩

end MetaMathlibExt
