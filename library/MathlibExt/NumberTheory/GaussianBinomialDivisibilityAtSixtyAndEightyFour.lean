/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtyGaussian
open Polynomial Finset MathlibExt
/-- The two values of $n$ treated in this file: $n=60$ for `false` and $n=84$ for `true`. -/
@[expose] public def N (b : Bool) : ℕ := if b then 84 else 60
/-- Indices for $k$: the elements of `Fin (N b / 2)`. The index $i$ stands for $k=i+1$, so the
indices run over $1\le k\le n/2$, where $n$ is `N b`. -/
public abbrev I (b : Bool) := Fin (N b/2)
/-- The value $k=i+1$ that the index $i$ stands for. -/
public abbrev k {b : Bool} (i : I b) := i.val+1
private def U := Icc 1 84
/-- The set of $d$ with $1\le d\le 84$ and
$\lfloor n/d\rfloor>\lfloor k/d\rfloor+\lfloor(n-k)/d\rfloor$, where $n$ is `N b` and $k$ is
`k i`. The main theorem of this file proves that $G_{n,k}$ is the product of the cyclotomic
polynomials $\Phi_d$ over this set. -/
public def orders (b : Bool) (i : I b) := U.filter (fun d => N b/d>k i/d+(N b-k i)/d)
/-- The Gaussian binomial polynomial $G_{n,k}(X)={n\brack k}_X$ in $\mathbb Q[X]$, where $n$ is
`N b` and $k$ is `k i`. -/
public noncomputable def G (b : Bool) (i : I b) : ℚ[X] := gaussBinom X (N b) (k i)
private noncomputable def phi (d : ℕ) := cyclotomic d ℚ
private noncomputable def fac (n : ℕ) := ∏ d∈U,(phi d)^(n/d)
private lemma pos {d : ℕ} (h : d ∈ U) : 0<d := (mem_Icc.mp h).1
private lemma fac_ne (n : ℕ) : fac n≠0 := prod_ne_zero_iff.mpr (fun d _ => pow_ne_zero _
    (cyclotomic_ne_zero d ℚ))
private lemma factorStep (n : ℕ) (hn : n < 84) : fac (n+1)=fac n*(X^(n+1)-1) := by
  have setEq : U.filter (fun d => d∣n+1)=(n+1).divisors := by
    ext d; simp only [U,mem_filter,mem_Icc,Nat.mem_divisors,ne_eq,Nat.succ_ne_zero,
      not_false_eq_true,and_true]; constructor
    · exact And.right
    · intro dvd; have lo:=Nat.pos_of_dvd_of_pos dvd (Nat.succ_pos n)
      have hi:=Nat.le_of_dvd (Nat.succ_pos n) dvd; exact ⟨⟨by omega,by omega⟩,dvd⟩
  have eq (d:ℕ) : (phi d)^((n+1)/d)=phi d^(n/d)*(if d∣n+1 then phi d else 1) := by
    rw [Nat.succ_div,pow_add]; split_ifs <;> simp
  unfold fac; simp_rw [eq]; rw [prod_mul_distrib,←prod_filter,setEq]
  rw [←prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos n) ℚ]; rfl
private lemma productEq (n : ℕ) (hn : n ≤ 84) : qPochFin (X:ℚ[X]) n = (-1) ^ n * fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => rw [qPochFin_succ,ih (by omega),factorStep n (by omega),pow_succ]; ring
private lemma factorG (b : Bool) (i : I b) : G b i=∏ d∈orders b i,phi d := by
  have nb:N b≤84 := by cases b <;> decide
  have kb:k i≤N b := by have h:=i.isLt; dsimp only [k]; omega
  have e:=gaussBinom_mul_qPochFin_mul_qPochFin (X:ℚ[X]) (N b) (k i) kb
  rw [productEq _ (by omega),productEq _ (by omega),productEq _ nb] at e
  have eq : (∏ d∈orders b i,phi d)*fac (k i)*fac (N b-k i)=fac (N b) := by
    unfold orders fac; rw [prod_filter,←prod_mul_distrib,←prod_mul_distrib]; apply prod_congr rfl
    intro d hd; let t : Fin 85 := ⟨d,by have := (mem_Icc.mp hd).2; omega⟩
    have test := (by decide +kernel : ∀ (b:Bool) (i:I b) (d:Fin 85),
      N b/d.val=(if N b/d.val>k i/d.val+(N b-k i)/d.val then 1 else 0)+k i/d.val+(N b-k
        i)/d.val) b i t
    dsimp [t] at test
    conv_rhs => rw [test,pow_add,pow_add]
    split_ifs <;> simp
  have neg : (-1:ℚ[X])^(k i)*(-1)^(N b-k i)=(-1)^(N b) := by rw [←pow_add,Nat.add_sub_of_le kb]
  have p : G b i*fac (k i)*fac (N b-k i)=fac (N b) := by
    apply mul_left_cancel₀ (show (-1:ℚ[X])^(N b)≠0 by simp)
    calc
      _ = gaussBinom X (N b) (k i)*((-1)^k i*fac (k i))*((-1)^(N b-k i)*fac (N b-k i)) := by
        rw [←neg]; unfold G; ring
      _ = _ := e
  exact mul_right_cancel₀ (fac_ne _) (mul_right_cancel₀ (fac_ne _) (p.trans eq.symm))
private lemma orderTest (b : Bool) (i j : I b) : G b i∣G b j ↔ orders b i⊆orders b j := by
  rw [factorG,factorG]; constructor
  · intro rel d hd; have hd':=pos (mem_filter.mp hd).1; have irr:=cyclotomic.irreducible_rat hd'
    have dv:phi d∣∏ t∈orders b j,phi t := (dvd_prod_of_mem phi hd).trans rel
    obtain ⟨z,hz,zd⟩:=irr.prime.exists_mem_finset_dvd dv
    have eq:=eq_of_monic_of_associated (cyclotomic.monic d ℚ) (cyclotomic.monic z ℚ)
      ((irr.dvd_irreducible_iff_associated (cyclotomic.irreducible_rat (pos
        (mem_filter.mp hz).1))).mp zd)
    exact (cyclotomic_injective eq).symm ▸ hz
  · exact prod_dvd_prod_of_subset _ _ _
private def masks60 := #[272962625,308622402,72684868,172078280,4112,32,64,128,256,512,1024,
    2048,4096,8192,
    16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,
    33554432,67108864,134217728,268435456,536870912]
private def masks84 := #[1169594586129,1315659126290,349322958100,561623699608,16,16416,64,
    128,256,512,1024,
    2048,4096,8192,16384,98304,65536,131072,262144,524288,1048576,2097152,4194304,8388608,
    16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,
    4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,
    549755813888,1099511627776,2199023255552]
/-- A stored table: `divides b i j` is bit $j$ of the $i$-th entry of a precomputed list of
bitmasks for $n$, where $n$ is `N b`. The main theorem of this file proves that it is true
exactly when $G_{n,k}$ divides $G_{n,k'}$ in $\mathbb Q[X]$, where $k$ is `k i` and $k'$ is
`k j`. -/
public def divides (b : Bool) (i j : I b) := ((if b then masks84 else masks60).getD i.val
    0).testBit j.val
private lemma actual (b : Bool) (i j : I b) : G b i∣G b j ↔ divides b i j=true := by
  rw [orderTest]
  exact (by decide +kernel : ∀ (b:Bool) (i j:I b), orders b i⊆orders b j ↔ divides b i j=true) b i j
/-- The pairs of indices $(i,j)$ with $i<j$ for which `divides b i j` holds. By the main theorem
of this file, these are the pairs $k<k'$ with $G_{n,k}\mid G_{n,k'}$ in $\mathbb Q[X]$. -/
public def pairs (b : Bool) := Finset.univ.filter (fun (ij:I b × I b) => ij.1 < ij.2 ∧
    divides b ij.1 ij.2)
end MurtyGaussian
open MurtyGaussian

/-- **Divisibility chains among Gaussian coefficients at sixty and eighty-four.**
Let $G_{n,k}(X)$ be the Gaussian binomial polynomial, with $1\le k\le n/2$.
Over $\mathbb Q[X]$ there are exactly 37 pairs $j<k$ with $G_{60,j}\mid G_{60,k}$,
and no chain of three. At 84 there are 57 pairs and just one chain of three,
$4,16,17$. The largest number of distinct cyclotomic factors is 45 at 60, attained
only at 29, and 61 at 84, attained at 37 and 41. The factor $\Phi_d$ occurs once
precisely when $\lfloor n/d\rfloor>\lfloor k/d\rfloor+\lfloor(n-k)/d\rfloor$.

Source: M. Ram Murty, *Unimodal sequences: From Isaac Newton to June Huh*, *International
Journal of Number Theory* (2024), DOI 10.1142/S1793042124300011,
[§5, eqs. (5)–(6), pp. 5–6](https://www.queensu.ca/academia/ram-murty/sites/acadmurtwww/files/uploaded_files/Papers/unimodal.pdf#page=6).
The source supplies the definition (5) of the Gaussian binomial coefficient and its
recurrence (6). The cyclotomic factorization criterion, the divisibility pairs and chains and
the factor counts are derived here. -/
public theorem divisibility_chains_among_gaussian_coefficients_at_sixty_and_eighty_four :
    (∀ (b:Bool) (i:I b), G b i=∏ d∈orders b i,Polynomial.cyclotomic d ℚ) ∧
    (∀ (b:Bool) (i j:I b), G b i∣G b j ↔ divides b i j=true) ∧
    (∀ b:Bool,(pairs b).card=(if b then 57 else 37)) ∧
    (∀ (b:Bool) (i j l:I b), i<j → j<l → (divides b i j ∧ divides b j l ↔ b=true ∧ k i=4 ∧
      k j=16 ∧ k l=17)) ∧
    (∀ (b:Bool) (i:I b),(orders b i).card≤(if b then 61 else 45) ∧
      ((orders b i).card=(if b then 61 else 45) ↔ (if b then k i=37 ∨ k i=41 else k i=29))) := by
  exact ⟨factorG,actual,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
