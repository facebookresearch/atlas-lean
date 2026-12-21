/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ZagierHeckeLines
/-- **Index set of the moduli.** Indices $0,\dots,11$ stand for $2^1,\dots,2^{12}$ and indices
$12,\dots,19$ for $3^1,\dots,3^8$. -/
public abbrev I := Fin 20
/-- **Prime of an index.** $2$ for the first twelve indices, $3$ for the last eight. -/
public def prime (i : I) : ℕ := if i.val<12 then 2 else 3
/-- **Exponent of an index.** $i+1$ for $i<12$ and $i-11$ otherwise. -/
public def depth (i : I) := if i.val<12 then i.val+1 else i.val-11
/-- **Modulus of an index.** `prime i ^ depth i`. -/
public def modN (i : I) := prime i^depth i
/-- **Every modulus is nonzero.** -/
public instance positive (i : I) : NeZero (modN i) := ⟨(by decide +kernel : ∀ i:I,modN i≠0) i⟩
/-- **Coefficient ring of an index.** The integers modulo `modN i`. -/
public abbrev K (i : I) := ZMod (modN i)
/-- **Coordinate vectors.** Pairs of elements of `A`, read as coordinates in the basis
`A`, `B`. -/
public abbrev V (A : Type*) := A×A
private def sm {A : Type*} [CommRing A] (a : A) (v : V A) := (a*v.1,a*v.2)
/-- **Line through a vector.** The set of scalar multiples $(av_1,av_2)$ of `v`. -/
public def line {A : Type*} [CommRing A] (v : V A) : Set (V A) := Set.range (fun a:A => sm a v)
/-- **The matrix of $T_2$.** Sends $(x,y)$ to $(696x+y,\ 20736000x+384y)$. -/
public def T2 {A : Type*} [CommRing A] (v : V A) : V A := (696*v.1+v.2,20736000*v.1+384*v.2)
/-- **The matrix of $T_3$.** Sends $(x,y)$ to $(162252x-48y,\ -995328000x+177228y)$. -/
public def T3 {A : Type*} [CommRing A] (v : V A) : V A :=
  (162252*v.1-48*v.2,-995328000*v.1+177228*v.2)
/-- **Invariance.** `f` maps every point of `L` into `L`. -/
public def stable {A : Type*} [CommRing A] (f : V A → V A) (L : Set (V A)) := ∀ v∈L,f v∈L
/-- **Free line.** `L` is the line through a vector one of whose coordinates is a unit. -/
public def projective (i : I) (L : Set (V (K i))) :=
  ∃ v:V (K i),(IsUnit v.1 ∨ IsUnit v.2) ∧ L=line v
/-- **Common invariant free line.** `L` is a free line over $\mathbb Z/p^e$ that is invariant
under both `T2` and `T3`. -/
public def good (i : I) (L : Set (V (K i))) := projective i L ∧ stable T2 L ∧ stable T3 L
private lemma scalarLine {A : Type*} [CommRing A]
    (a : Aˣ) (v : V A) : line (sm a.val v)=line v := by
  ext w; constructor
  · rintro ⟨b,rfl⟩; exact ⟨b*a,by simp [sm,mul_assoc]⟩
  · rintro ⟨b,rfl⟩; exact ⟨b*↑a⁻¹,by simp [sm,mul_assoc]⟩
private lemma vert {A : Type*} [CommRing A] (_x y : A) (w : V A) : w∈line (1,y) ↔ w.2=w.1*y := by
  constructor; · rintro ⟨a,rfl⟩; simp [sm]
  · intro h; exact ⟨w.1,Prod.ext (mul_one _) h.symm⟩
private lemma horiz {A : Type*} [CommRing A] (x : A) (w : V A) : w∈line (x,1) ↔ w.1=w.2*x := by
  constructor; · rintro ⟨a,rfl⟩; simp [sm]
  · intro h; exact ⟨w.2,Prod.ext h.symm (mul_one _)⟩
private lemma eigen (i : I) (t : K i) : good i (line (1,t)) ↔ (t+156)^2=20760336 := by
  constructor
  · rintro ⟨_,h,_⟩; have eq:=(vert t t _).mp (h (1,t) ((vert t t _).mpr (by simp)))
    dsimp [T2] at eq; linear_combination -eq
  · intro e; refine ⟨⟨(1,t),Or.inl isUnit_one,rfl⟩,?_,?_⟩
    · rintro _ ⟨b,rfl⟩; rw [vert t t]; dsimp [T2,sm]; linear_combination -b*e
    · rintro _ ⟨b,rfl⟩; rw [vert t t]; dsimp [T3,sm]; linear_combination 48*b*e
set_option maxRecDepth 30000 in
-- Test all 6561 residue classes in the largest second chart.
private lemma second (i : I) (u : K i) (non : ¬IsUnit u) : ¬stable T2 (line (u, 1)) := by
  intro h; have eq:=(horiz u _).mp (h (u,1) ((horiz u _).mpr (by simp))); dsimp [T2] at eq
  have chk : ∀ (i:I) (u:K i), ¬u.val.Coprime (modN i) → 696*u+1≠(20736000*u+384)*u := by
    decide +kernel
  have notCoprime : ¬u.val.Coprime (modN i) := by
    intro hc; apply non; simpa using (ZMod.isUnit_iff_coprime u.val (modN i)).mpr hc
  exact chk i u notCoprime (by simpa using eq)
private lemma normal (i : I) (L : Set (V (K i))) (h : good i L) : ∃ t:K i,L=line (1,t) := by
  obtain ⟨⟨⟨x,y⟩,unit,rfl⟩,stable2,_⟩:=h
  by_cases h:IsUnit x
  · obtain ⟨a,rfl⟩:=h; refine ⟨↑a⁻¹*y,?_⟩; have e:=scalarLine a (1,↑a⁻¹*y)
    simpa [sm,mul_assoc] using e
  · obtain ⟨b,rfl⟩:=unit.resolve_left h
    let u:K i:=↑b⁻¹*x
    have e:line (x,(b:K i))=line (u,1) := by simpa [u,sm,mul_assoc] using scalarLine b (u,1)
    have nu : ¬IsUnit u := by intro v; apply h; have t:=b.isUnit.mul v; simpa [u,mul_assoc] using t
    exact False.elim (second i u nu (e ▸ stable2))
private lemma uniqueSlope (i : I) (s t : K i) (eq : line (1, s) = line (1, t)) : s=t := by
  have v:(1,s)∈line (1,t) := eq ▸ (vert s s _).mpr (by simp)
  simpa using (vert t t _).mp v
/-- **Slopes of the eigenline equation.** The residues $t$ modulo `modN i` with
$(t+156)^2=20760336$. -/
public def roots (i : I) := Finset.univ.filter (fun t:K i => (t+156)^2=20760336)
private noncomputable def identify (i : I) : ↥(roots i) ≃ {L:Set (V (K i)) // good i L} :=
  Equiv.ofBijective (fun t => ⟨line (1,t.val),(eigen _ _).mpr (Finset.mem_filter.mp t.2).2⟩) <| by
    constructor
    · intro s t e; apply Subtype.ext; exact uniqueSlope _ _ _ (congrArg Subtype.val e)
    · intro L; obtain ⟨t,e⟩:=normal i L.val L.2
      refine ⟨⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(eigen i t).mp (e ▸ L.2)⟩⟩,
        Subtype.ext e.symm⟩
/-- **The line counts.** The explicit list $1,2,2,4,4,8,16,16,16,16,16,16$ for the powers of 2
and $1,3,6,6,6,6,6,6$ for the powers of 3. -/
public def counts : I → ℕ := ![1,2,2,4,4,8,16,16,16,16,16,16,1,3,6,6,6,6,6,6]
/-- **Eigenline equation for natural numbers.** $(t+156)^2\equiv20760336\pmod q$. -/
@[expose] public def rootAt (q t : ℕ) := (t+156)^2%q=20760336%q
/-- **The eigenline equation is decidable.** -/
public instance rootDec (q t : ℕ) : Decidable (rootAt q t) := by unfold rootAt; infer_instance
/-- **Number of lifts of a root.** The number of $j<p$ such that $t+p^ej$ satisfies the
eigenline equation modulo $p^{e+1}$, where $p$ = `prime i` and $p^e$ = `modN i`. -/
public def lifts (i : I) (t : ℕ) := ((Finset.range (prime i)).filter (fun j => rootAt
    (modN i*prime i) (t+modN i*j))).card
-- Initial coefficients of the two weight-24 cusp forms.
private def e4 (j : ℕ) : ℤ := if j=0 then 1 else 240*∑ d∈(Finset.range (j+1)).filter
    (fun d => d∣j), (d:ℤ)^3
private def prodQ (f g : ℕ → ℤ) (n : ℕ) := ∑ j∈Finset.range (n+1),f j*g (n-j)
private def delta0 : ℕ → ℕ → ℤ
  | 0,n => if n=1 then 1 else 0
  | k+1,n => ∑ r∈Finset.range (n/(k+1)+1),(-1:ℤ)^r*(24:ℕ).choose r*delta0 k (n-(k+1)*r)
/-- **Coefficients of the first basis form.** `A n` is the $n$-th coefficient of
$q\prod_{m=1}^{6}(1-q^m)^{24}\cdot E_4^3$, the product formula for $\Delta$ cut after six factors
times $E_4^3$ with $E_4=1+240\sum\sigma_3(n)q^n$. -/
public def A (n : ℕ) := prodQ (delta0 6) (prodQ e4 (prodQ e4 e4)) n
/-- **Coefficients of the second basis form.** `B n` is the $n$-th coefficient of the square of
$q\prod_{m=1}^{6}(1-q^m)^{24}$. -/
public def B (n : ℕ) := prodQ (delta0 6) (delta0 6) n
/-- **Hecke coefficient.** `hecke p n f` is $\sum_{t\mid(p,n)}t^{23}f(pn/t^2)$, the $n$-th
coefficient of $T_pf$ in weight 24 (Zagier's formula (42)). -/
public def hecke (p n : ℕ) (f : ℕ → ℤ) := ∑ t∈(Finset.Icc 1 (Nat.gcd p n)).filter
    (fun t => t∣Nat.gcd p n),(t:ℤ)^23*f (p*n/t^2)
/-- **Coordinates of a Hecke image.** With $x$ = `hecke p 1 f`, the pair
$(x,\ \text{hecke }p\ 2\ f-696x)$: the coordinates in the basis $A,B$ determined by the first
two coefficients of $T_pf$. -/
public def image (p : ℕ) (f : ℕ → ℤ) := let x:=hecke p 1 f; (x,hecke p 2 f-696*x)
end ZagierHeckeLines
open ZagierHeckeLines

set_option maxHeartbeats 1500000 in
-- Count the first-chart roots through moduli 4096 and 6561.
set_option maxRecDepth 30000 in
-- Count all modular slopes and their lifts at the last specified depths.
/-- **Simultaneous Hecke lines in weight twenty-four at two and three.**
In the basis $A=\Delta E_4^3,B=\Delta^2$ of weight-24 cusp forms, the coefficient
action gives $T_2=\begin{pmatrix}696&1\\20736000&384\end{pmatrix}$ and
$T_3=195660I-48T_2$. Over $\mathbb Z/p^e$ their common invariant free lines are
uniquely generated in the form $(1,t)$ with $(t+156)^2=20760336$. At 2, for
$1\le e\le12$, the counts are $1,2,2,4,4,8,16,16,16,16,16,16$. At 3, for
$1\le e\le8$, they are $1,3,6,6,6,6,6,6$. At 2, from depths seven through eleven,
eight lines lift twice and eight fail to lift. At 3, from depths three through seven,
two lines lift three ways and four fail to lift.

Source: Don Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular
Forms*, Springer (2008), pp. 1–103:
[§4.1, eq. (42) and the weight-24 Hecke example, pp. 38–39](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=39). -/
public theorem simultaneous_hecke_lines_in_weight_twenty_four_at_two_and_three :
    (image 2 A=(696,20736000) ∧ image 2 B=(1,384) ∧ image 3 A=(162252,-995328000) ∧
      image 3 B=(-48,177228)) ∧
    (∀ (i:I) (t:K i), good i (line (1,t)) ↔ (t+156)^2=20760336) ∧
    (∀ (i:I) (L:Set (V (K i))),good i L → ∃! t:K i,L=line (1,t)) ∧
    (∀ i:I,Nat.card {L:Set (V (K i)) // good i L}=counts i) ∧
    (∀ (i:I) (t:K i),t∈roots i ↔ rootAt (modN i) t.val) ∧
    (∀ i:I, let q:=modN i;let p:=prime i;let E:=depth i
      ((p=2 ∧ 7≤E ∧ E<12) ∨ (p=3 ∧ 3≤E ∧ E<8)) →
        ((Finset.range q).filter (fun t => rootAt q t ∧ lifts i t=0)).card=(if p=2 then 8 else 4) ∧
        ((Finset.range q).filter (fun t => rootAt q t ∧ lifts i t=p)).card=(if p=2 then 8
          else 2)) := by
  refine ⟨by decide +kernel,eigen,?_,?_,by decide +kernel,by decide +kernel⟩
  · intro i L h; obtain ⟨t,e⟩:=normal _ _ h
    exact ⟨t,e,fun s v => uniqueSlope _ _ _ (v.symm.trans e)⟩
  · intro i; rw [←Nat.card_congr (identify i),Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (by decide +kernel : ∀ i:I,(roots i).card=counts i) i
end MetaMathlibExt
