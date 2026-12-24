/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # Valuation plateaux of the partial sums of the dyadic logarithm -/

namespace MetaMathlibExt
open Finset
private noncomputable abbrev V := padicValRat 2
private noncomputable abbrev v (n : ℕ) := multiplicity 2 n
private def term (j : ℕ) : ℚ := 2^j/j
private def S (n : ℕ) : ℚ := ∑ k ∈ range n, term (k+1)
private lemma pos (j : ℕ) (H : j ≠ 0) : 0 < term j := by dsimp [term];positivity
private lemma sp (n : ℕ) : S (n+1)=S n+term (n+1) := sum_range_succ ..
private lemma spos (n : ℕ) (h : n ≠ 0) : 0 < S n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h;rw [sp]
  exact add_pos_of_nonneg_of_pos (sum_nonneg (fun _ _ ↦ (pos _ (by omega)).le)) (pos _ (by omega))
private lemma tv (n : ℕ) (h : n ≠ 0) : V (term n) = (n : ℤ) - v n := by
  rw [term,V,padicValRat.div (p:=2) (by positivity) (by exact_mod_cast h),padicValRat.pow,
      padicValRat.of_nat,show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide : 1<2)];ring
private def f (n j : ℕ) : ℚ := (1-(-1:ℚ)^j)*n.choose j/j
private lemma trig (n j : ℕ) : (n+1:ℚ)*(f (n+1) j-f n j)=(1-(-1:ℚ)^j)*(n+1).choose j := by
  cases j with
  | zero => simp [f]
  | succ j =>
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n j)
    push_cast at h; dsimp only [f]; rw [Nat.choose_succ_succ] at *; push_cast at *
    field_simp; linear_combination (1-(-1:ℚ)^(j+1))*h
private lemma identity (n : ℕ) : S n=∑ j ∈ range (n+1), f n j := by
  induction n with
  | zero => simp [S,f]
  | succ n ih =>
    have ex : (∑ j ∈ range (n+1+1),f n j)=S n := by rw [sum_range_succ,← ih];simp [f]
    have e : (n+1:ℚ)*((∑ j ∈ range (n+1+1),f (n+1) j)-S n)=2^(n+1) := by
      rw [← ex,← sum_sub_distrib,mul_sum];simp_rw [trig,sub_mul,one_mul];rw [sum_sub_distrib]
      have A := Nat.sum_range_choose (n+1);have B := Int.alternating_sum_range_choose_of_ne
          (Nat.succ_ne_zero n)
      exact_mod_cast (show (∑ j ∈ range (n+1+1),((n+1).choose j:ℤ))-(∑ j ∈ range (n+1+1),
          (-1:ℤ)^j*(n+1).choose j)=2^(n+1) by rw [B,sub_zero];exact_mod_cast A)
    rw [sp,term]; push_cast; field_simp;linarith only [e]
private abbrev ge (d : ℤ) (q : ℚ) := q=0 ∨ d≤V q
private lemma geAdd {d : ℤ} {x y : ℚ} (a : ge d x) (b : ge d y) : ge d (x+y) := by
  rcases eq_or_ne (x+y) 0 with e|e
  · exact Or.inl e
  · rcases a with rfl|A
    · simpa using b
    · rcases b with rfl|B
      · simpa using Or.inr A
      · exact Or.inr ((le_min A B).trans (padicValRat.min_le_padicValRat_add e))
private lemma big (r : ℕ) : (r:ℤ)+1≤V (S (2^r)) := by
  have D := identity (2^r); have G (j : ℕ) (h : j∈range (2^r+1)) : ge (r+1) (f (2^r) j) := by
    by_cases E : Even j
    · left;simp [f,E.neg_one_pow]
    obtain ⟨k,K⟩ := Nat.not_even_iff_odd.mp E; have jp : 0<j := by omega
    dsimp only [f]; rw [(show Odd j from ⟨k,K⟩).neg_one_pow];norm_num only
    have n := Nat.choose_pos (by simpa using h : j≤(2:ℕ)^r)
    right
    rw [V,padicValRat.div (p:=2) (by positivity) (by positivity),padicValRat.mul (by norm_num)
        (by positivity),padicValRat.of_nat,padicValRat.of_nat,show padicValRat 2 (2:ℚ)=1 from
        padicValRat.self (by decide : 1<2)]
    have Z : v j=0 := multiplicity_eq_zero_of_not_dvd (by omega)
    have M : (2:ℕ)^r≠0 := by positivity
    obtain ⟨a,A⟩ := Nat.exists_eq_succ_of_ne_zero M
    obtain ⟨b,U⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    have C := Nat.add_one_mul_choose_eq a b
    change 2^r=a+1 at A;change j=b+1 at U;rw [← A,← U] at C
    have K : (2:ℕ)^r∣(2^r).choose j*j := ⟨a.choose b,C.symm⟩
    have co : Nat.Coprime (2^r) j := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left r
    have d := co.dvd_of_dvd_mul_right K
    have vv := (multiplicity_dvd_iff_le n.ne').mp d; dsimp only [v] at Z;omega
  have sum (s : Finset ℕ) (h : ∀ j∈s,ge (r+1) (f (2^r) j)) : ge (r+1) (∑ j∈s,f (2^r) j) := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl (by simp)
    | insert a s ns ih =>
      rw [sum_insert ns];exact geAdd (h _ (by simp)) (ih (fun j m ↦ h j (by simp [m])))
  have T := sum _ G;rw [← D] at T;exact T.resolve_left (spos _ (by positivity)).ne'
private lemma strong (r : ℕ) (R : 3 ≤ r) : (2 : ℤ) ^ r - r < V (S (2 ^ r)) := by
  let M : ℕ := 2^r; let b : ℤ := (M:ℤ)-r+1
  have mp : 0<M := by dsimp [M];positivity
  have gap (j : ℕ) (J : M<j) : b≤V (term j) := by
    rw [tv _ (by omega)]; have L := multiplicity_le_nat_log (p:=2) j
    have E (s : ℕ) : M+1+s<2^(r+1+s) := by
      induction s with
      | zero =>
        simp only [add_zero,pow_succ];have h : 1<M := one_lt_pow₀ (by decide)
            (by omega);dsimp only [M] at *;omega
      | succ s ih => rw [show r+1+(s+1)=(r+1+s)+1 by omega,pow_succ]; omega
    have log := Nat.log_lt_of_lt_pow (by omega : j≠0)
        (show j<2^(r+1+(j-(M+1))) by simpa [Nat.add_sub_of_le J] using E (j-(M+1)))
    dsimp only [b,v];omega
  have back (k : ℕ) : b≤V (S (M+k)) → b≤V (S M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro H;apply ih;let j := M+k+1
      have ne := (spos (M+k) (by omega)).ne';have h := gap j (by dsimp [j];omega)
      have eq : S (M+k+1)-term j=S (M+k) := by rw [sp];dsimp [j];ring
      have hh : b≤V (-term j) := by simpa only [V,padicValRat.neg] using h
      have T := geAdd (Or.inr H) (Or.inr hh)
      rw [show M+(k+1)=M+k+1 by omega,← sub_eq_add_neg,eq] at T;exact T.resolve_left ne
  have le := Nat.lt_two_pow_self (n:=M); have hi := big M
  have K := back (2^M-M) (by rw [Nat.add_sub_of_le le.le];dsimp [b];omega)
  dsimp only [b] at K;have T : (M:ℤ)-r<V (S M) := by omega
  simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using T
private lemma subVal (r s : ℕ) (h : 0 < s) (H : s < 2 ^ r) : v (2 ^ r - s) = v s := by
  have le := multiplicity_le_nat_log (p:=2) s; have l := Nat.log_lt_of_lt_pow h.ne' H
  let k := v s
  have D := pow_multiplicity_dvd (2:ℕ) s
  have N := pow_succ_multiplicity_not_dvd (p:=2) h.ne'
  have d : 2^k∣(2:ℕ)^r := pow_dvd_pow _ (by dsimp [k,v];omega)
  have e : 2^(k+1)∣(2:ℕ)^r := pow_dvd_pow _ (by dsimp [k,v];omega)
  apply multiplicity_eq_of_dvd_of_not_dvd (Nat.dvd_sub d D)
  intro T;apply N;have U := Nat.dvd_sub e T; rwa [Nat.sub_sub_self H.le] at U
private lemma oddUnit {z : ℚ} (Z : z ≠ 0) (H : V z = 0) : (¬(2 : ℤ) ∣ z.num) ∧ ¬(2 : ℕ) ∣ z.den :=
    by
  rw [V,padicValRat.multiplicity_sub_multiplicity] at H
  norm_num only [Nat.cast_ofNat] at H;have eq : multiplicity (2:ℤ) z.num=multiplicity 2 z.den :=
      by omega
  have fn := Int.finiteMultiplicity_iff.mpr (show (2:ℤ).natAbs≠1 ∧ z.num≠0 from ⟨by decide,
      Rat.num_ne_zero.mpr Z⟩)
  have fd := Nat.finiteMultiplicity_iff.mpr (show 2≠1 ∧ 0<z.den from ⟨by decide,z.den_pos⟩)
  have no : ¬((2:ℤ)∣z.num ∧ 2∣z.den) := by
    rintro ⟨a,b⟩;have D : 2∣z.num.natAbs.gcd z.den := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr
        a) b;rw [z.reduced.gcd_eq_one] at D;omega
  by_cases a : 2∣z.num
  · have d := multiplicity_pos_of_dvd a fn
    have b := (multiplicity_eq_zero fd).not.mp (show multiplicity 2 z.den≠0 by omega);tauto
  · have d := multiplicity_eq_zero_of_not_dvd a;exact ⟨a,(multiplicity_eq_zero fd).mp (by omega)⟩
private lemma equalRise (x y : ℚ) (X : x ≠ 0) (Y : y ≠ 0) (N : x - y ≠ 0) (E : V x =
    V y) : V x < V (x - y) := by
  let z := x/y;have Z : z≠0 := div_ne_zero X Y
  have e : V z=0 := by dsimp only [V,z];rw [padicValRat.div X Y];change V x-V y=0;omega
  have ⟨A,B⟩ := oddUnit Z e
  have D : (2:ℤ)∣z.num-(z.den:ℤ) := by omega
  have eq : z-1=(z.num-(z.den:ℤ):ℤ)/(z.den:ℚ) := by
    push_cast
    rw [sub_div,z.num_div_den,div_self (Nat.cast_ne_zero.mpr z.den_nz)]
  have K : z-1≠0 := by dsimp only [z];intro h;apply N;field_simp at h;linear_combination h
  have M : z.num-(z.den:ℤ)≠0 := by intro h;rw [eq,h] at K;simp at K
  have vpos : 0<V (z-1) := by
    rw [eq,V,padicValRat.div (Int.cast_ne_zero.mpr M) (Nat.cast_ne_zero.mpr z.den_nz),
        padicValRat.of_int_multiplicity,padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd B];simp only [Nat.cast_zero,sub_zero,Int.natCast_pos]
    exact multiplicity_pos_of_dvd D (Int.finiteMultiplicity_iff.mpr ⟨by decide,M⟩)
  have p : x-y=(z-1)*y := by dsimp [z];field_simp
  rw [p,V,padicValRat.mul K Y];change V x<V (z-1)+V y;omega

/-- **The exact dyadic logarithm plateau ending before each power of two.**
For $M=2^r$ with $r\ge3$, let $t$ be the least positive $s$ for which $s+v₂(s)\ge r$.
The partial sums $S_n=\sum_{j=1}^n2^j/j$ have valuation $M-r$ on $[M-t,M-1]$.
The right neighbor has higher valuation. At the left neighbor the valuation drops to
$M-t-v₂(t)$ if the threshold is crossed strictly, and rises if it is met exactly.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Example 8.10 and Theorem 8.11, pp. 29–30, for the partial sums and their logarithmic bound.
The maximal intervals and neighbor formulas are derived here. -/
public theorem the_exact_dyadic_logarithm_plateau_ending_before_each_power_of_two
    (r : ℕ) (R : 3 ≤ r) :
    let M := 2^r; let s (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, (2:ℚ)^(k+1)/(k+1:ℕ)
    let h : ℤ := (M:ℕ)- (r:ℤ)
    ∃ t : ℕ, 0<t ∧ r≤t+multiplicity 2 t ∧ (∀ j : ℕ, 0<j → j<t → j+multiplicity 2 j<r) ∧
      (∀ n : ℕ, M-t≤n → n<M → padicValRat 2 (s n)=h) ∧ h<padicValRat 2 (s M) ∧
      (if r=t+multiplicity 2 t then h<padicValRat 2 (s (M-t-1))
       else padicValRat 2 (s (M-t-1))=(M:ℤ)-t-multiplicity 2 t ∧ padicValRat 2 (s (M-t-1))<h) := by
  classical
  intro M s h
  have ex : ∃ t : ℕ, 0<t ∧ r≤t+v t := ⟨r,by omega,by omega⟩
  let t := Nat.find ex; have T := Nat.find_spec ex; change 0<t ∧ r≤t+v t at T
  have minimal (j : ℕ) (a : 0<j) (b : j<t) : j+v j<r := by
    by_contra! no;exact (Nat.find_min ex b) ⟨a,no⟩
  have tr : t≤r := Nat.find_min' ex ⟨by omega,by omega⟩
  have mr : r+1<M := by
    have gen (n : ℕ) : n+3+1<2^(n+3) := by
      induction n with | zero => decide | succ n ih => rw [show n+1+3=n+3+1 by omega,pow_succ];omega
    have E := gen (r-3);dsimp only [M];rwa [Nat.sub_add_cancel (by omega : 3≤r)] at E
  have high : h<V (S M) := by simpa only [h,M,Nat.cast_pow,Nat.cast_ofNat] using strong r R
  have right : V (term M)=h := by rw [tv _ (by omega)];dsimp [h,M,v];rw [Nat.multiplicity_prime_pow]
  have eq (n : ℕ) (N : 0<n) : S (n-1)=S n-term n := by
    have K := sp (n-1);rw [Nat.sub_add_cancel N] at K;linarith
  have walk (n : ℕ) (N : 1<n) (a : V (S n)≠V (term n)) : V (S (n-1))=min (V (S n)) (V (term n)) :=
      by
    have B := eq n (by omega);have ne : S n+ -term n≠0 := by
      rw [← sub_eq_add_neg,← B];exact (spos _ (by omega)).ne'
    rw [B,sub_eq_add_neg,V,padicValRat.add_eq_min (p:=2) ne (spos _
        (by omega)).ne' (neg_ne_zero.mpr (pos _ (by omega)).ne') (by simpa only [V,
        padicValRat.neg] using a),padicValRat.neg]
  have val (d : ℕ) (D : 0<d) (L : d≤t) : V (S (M-d))=h := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases d0 : d=0
      · subst d; have j := walk M (by omega) (by omega);rw [right,min_eq_right high.le] at j;exact j
      · have H := ih (by omega) (by omega);have lo := minimal d (by omega) (by omega)
        have K : h<V (term (M-d)) := by
          rw [tv _ (by omega),subVal r d (by omega) (by omega),Nat.cast_sub
              (by omega : d≤M)];dsimp [h];omega
        have j := walk (M-d) (by omega) (by omega);rw [H,min_eq_left K.le] at j;exact j
  have last := val t T.1 le_rfl
  have tt : V (term (M-t))=(M:ℤ)-t-v t := by
    rw [tv _ (by omega),subVal r t T.1 (by omega),Nat.cast_sub (by omega : t≤M)]
  refine ⟨t,T.1,T.2,minimal,?_,high,?_⟩
  · intro n lo hi;have k := val (M-n) (by omega) (by omega);rwa [Nat.sub_sub_self hi.le] at k
  · change (if r=t+v t then h<V (S (M-t-1)) else V (S (M-t-1))=(M:ℤ)-t-v t ∧ V (S (M-t-1))<h)
    split_ifs with E
    · have e : V (S (M-t))=V (term (M-t)) := by rw [last,tt];dsimp only [h];omega
      have P : 0<M-t := by omega
      have nz : S (M-t)-term (M-t)≠0 := by rw [← eq _ P];exact (spos _ (by omega)).ne'
      have K := equalRise _ _ (spos _ P.ne').ne' (pos _ P.ne').ne' nz e
      rwa [last,← eq _ (by omega)] at K
    · have lo : V (term (M-t))<h := by rw [tt];dsimp only [h];omega
      have k := walk (M-t) (by omega) (by omega);rw [last,min_eq_right lo.le] at k;exact ⟨k.trans
          tt,k ▸ lo⟩

end MetaMathlibExt
