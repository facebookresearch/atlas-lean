/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FriendlyRadicals
/-- **The number** $\sqrt2+\sqrt3$. -/
public noncomputable def alpha := Real.sqrt 2+Real.sqrt 3
/-- **Forty-digit decimal numerator**: $N$ with $|\sqrt2+\sqrt3-N/10^{40}|<10^{-40}$. -/
public def decimalNumerator : ℕ := 31462643699419723423291350657155704455124
private def scale : ℕ := 10^90
private def lowTwo : ℕ :=
    1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534
private def lowThree : ℕ :=
    1732050807568877293527446341505872366942805253810380628055806979451933016908800037081146186
private def initialLo : ℚ := ((lowTwo+lowThree:ℕ):ℚ)/scale
private def initialHi : ℚ := ((lowTwo+lowThree+2:ℕ):ℚ)/scale
private lemma rootBounds (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 ≤ c) (e : ℝ) (he : 0 < e)
    (lo : c ^ 2 < a) (hi : a < (c + e) ^ 2) : c<Real.sqrt a ∧ Real.sqrt a<c + e := by
  have := Real.sq_sqrt ha; have := Real.sqrt_nonneg a
  constructor
  · nlinarith [sq_nonneg (Real.sqrt a-c)]
  · nlinarith [sq_nonneg (Real.sqrt a-(c+e))]
private lemma initial : (initialLo:ℝ)<alpha ∧ alpha<(initialHi:ℝ) := by
  have a:=rootBounds 2 (by norm_num) ((lowTwo:ℝ)/scale) (by positivity) (1/(scale:ℝ))
    (by norm_num [scale]) (by norm_num [scale,lowTwo]) (by norm_num [scale,lowTwo])
  have b:=rootBounds 3 (by norm_num) ((lowThree:ℝ)/scale) (by positivity) (1/(scale:ℝ))
    (by norm_num [scale]) (by norm_num [scale,lowThree]) (by norm_num [scale,lowThree])
  unfold alpha initialLo initialHi; push_cast
  simp only [add_div]; rw [show (2:ℝ)/scale=1/scale+1/scale by ring]
  constructor <;> linarith [a.1,a.2,b.1,b.2]
private lemma dec : |alpha-(decimalNumerator:ℝ)/10^40|<1/(10:ℝ)^40 := by
  have h:=initial; rw [abs_lt]; constructor
  · have v : (decimalNumerator:ℝ)/10^40-1/10^40 ≤ (initialLo:ℝ) := by
      norm_num [decimalNumerator,initialLo,scale,lowTwo,lowThree]
    linarith [h.1]
  · have v : (initialHi:ℝ)≤(decimalNumerator:ℝ)/10^40+1/10^40 := by
      norm_num [decimalNumerator,initialHi,scale,lowTwo,lowThree]
    linarith [h.2]
/-- **The first forty continued-fraction quotients** of $\sqrt2+\sqrt3$, starting with its
integer part $3$. -/
public def digit : Fin 40 → ℤ := ![3,6,1,5,7,1,1,4,1,38,43,1,3,2,1,1,1,1,2,4,1,4,5,1,5,1,7,22,
    2,5,1,1,2,1,1,31,2,1,1,3]
private noncomputable def tail : ℕ → ℝ
  | 0 => alpha
  | n+1 => 1/(tail n-⌊tail n⌋)
private def box : ℕ → ℚ × ℚ
  | 0 => (initialLo,initialHi)
  | n+1 => let a:ℚ:=digit (Fin.ofNat 40 n); let b:=box n; (1/(b.2-a),1/(b.1-a))
private lemma test (i : Fin 40) : (digit i:ℚ)<(box i.val).1 ∧ (box i.val).2<(digit i:ℚ)+1 :=
  (by decide +kernel : ∀ i : Fin 40, (digit i:ℚ)<(box i.val).1 ∧ (box i.val).2<(digit i:ℚ)+1) i
private lemma realBox (n : ℕ) (hn : n ≤ 40) : ((box n).1:ℝ)<tail n ∧ tail n<((box n).2:ℝ) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    obtain ⟨L,H⟩:=ih (by omega); let i : Fin 40 := ⟨n,by omega⟩
    have ed : Fin.ofNat 40 n=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
    have lo : (digit i:ℝ)<((box n).1:ℝ) := by exact_mod_cast (test i).1
    have hi : ((box n).2:ℝ)<(digit i:ℝ)+1 := by exact_mod_cast (test i).2
    have fl:=Int.floor_eq_iff.mpr ⟨le_of_lt (lo.trans L),H.trans hi⟩
    simp only [box,tail,ed,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_intCast,fl]
    exact ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith),
      one_div_lt_one_div_of_lt (by linarith) (by linarith)⟩
private lemma actual (i : Fin 40) : ⌊tail i.val⌋=digit i := by
  have a:=realBox i.val i.isLt.le
  have l : (digit i:ℝ)<((box i.val).1:ℝ) := by exact_mod_cast (test i).1
  have h : ((box i.val).2:ℝ)<(digit i:ℝ)+1 := by exact_mod_cast (test i).2
  exact Int.floor_eq_iff.mpr ⟨(l.trans a.1).le,a.2.trans h⟩
private def continuant : ℕ → (ℤ×ℤ) × (ℤ×ℤ)
  | 0 => ((1,0),(0,1))
  | n+1 => let ((p,q),(r,s)):=continuant n; let a:=digit (Fin.ofNat 40 n)
           ((a*p+r,a*q+s),(p,q))
open GenContFract in
private lemma fract_ne (n : ℕ) (hn : n < 40) : Int.fract (tail n) ≠ 0 := by
  have a := realBox n hn.le
  have l : (digit ⟨n, hn⟩ : ℝ) < ((box n).1 : ℝ) := by exact_mod_cast (test ⟨n, hn⟩).1
  have f := actual ⟨n, hn⟩
  rw [Int.fract, f]; linarith [a.1]
open GenContFract in
private lemma streamEq (n : ℕ) (hn : n < 40) :
    IntFractPair.stream alpha n = some (IntFractPair.of (tail n)) := by
  induction n with
  | zero => exact IntFractPair.stream_zero alpha
  | succ n ih =>
    rw [IntFractPair.stream_succ_of_some (ih (by omega)) (fract_ne n (by omega))]
    congr 2
    change (Int.fract (tail n))⁻¹ = 1 / (tail n - ⌊tail n⌋)
    rw [Int.fract, one_div]
open GenContFract in
private lemma sEq (n : ℕ) (hn : n < 39) :
    (GenContFract.of alpha).s.get? n = some ⟨1, (digit ⟨n + 1, by omega⟩ : ℝ)⟩ := by
  rw [get?_of_eq_some_of_succ_get?_intFractPair_stream (streamEq (n + 1) (by omega))]
  change some (⟨1, ((⌊tail (n + 1)⌋ : ℤ) : ℝ)⟩ : GenContFract.Pair ℝ) = _
  rw [actual ⟨n + 1, by omega⟩]
private lemma contStep (n : ℕ) : continuant (n + 1) =
    ((digit (Fin.ofNat 40 n) * (continuant n).1.1 + (continuant n).2.1,
      digit (Fin.ofNat 40 n) * (continuant n).1.2 + (continuant n).2.2), (continuant n).1) := by
  conv_lhs => rw [continuant]
open GenContFract in
private lemma contsEq (n : ℕ) (hn : n ≤ 39) :
    (GenContFract.of alpha).contsAux n =
        ⟨((continuant n).1.1 : ℝ), ((continuant n).1.2 : ℝ)⟩ ∧
      (GenContFract.of alpha).contsAux (n + 1) =
        ⟨((continuant (n + 1)).1.1 : ℝ), ((continuant (n + 1)).1.2 : ℝ)⟩ := by
  induction n with
  | zero =>
    refine ⟨by simp [continuant, contsAux], ?_⟩
    rw [first_contAux_eq_h_one, of_h_eq_floor, contStep]
    change (⟨((⌊tail 0⌋ : ℤ) : ℝ), 1⟩ : Pair ℝ) = _
    rw [show ⌊tail 0⌋ = digit 0 from actual 0]; simp [continuant]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    refine ⟨h1, ?_⟩
    rw [contsAux_recurrence (sEq n (by omega)) h0 h1, contStep (n + 1), contStep n]
    have e : Fin.ofNat 40 (n + 1) = ⟨n + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [e]; push_cast; ring_nf
/-- **Indices of the four denominator caps.** -/
public abbrev I := Fin 4
/-- **The denominator caps** $10^2,10^4,10^6,10^8$. -/
public def cap : I → ℕ := ![100,10000,1000000,100000000]
private def leftN : I → ℤ := ![280,10949,2986173,241985545]
private def leftD : I → ℤ := ![89,3480,949117,76912019]
private def rightN : I → ℤ := ![129,30868,425032,167561149]
private def rightD : I → ℤ := ![41,9811,135091,53257174]
private def leftQ (i : I) : ℚ := (leftN i:ℚ)/leftD i
private def rightQ (i : I) : ℚ := (rightN i:ℚ)/rightD i
/-- **The nearest rational** to $\sqrt2+\sqrt3$ with positive denominator at most `cap i`:
$129/41$, $10949/3480$, $425032/135091$ and $241985545/76912019$ (proved in the theorem). -/
public def near (i : I) : ℚ := if i=0 ∨ i=2 then rightQ i else leftQ i
private lemma separate (i : I) (p : ℤ) (q : ℕ) (hq : 0 < q) (bound : q ≤ cap i) :
    (p:ℚ)/q≤leftQ i ∨ rightQ i≤(p:ℚ)/q := by
  by_contra! h
  have data := (by decide +kernel : ∀ i:I, 0<leftD i ∧ 0<rightD i ∧
    rightN i*leftD i-leftN i*rightD i=1 ∧ (cap i:ℤ)<leftD i+rightD i) i
  have q0 : (0:ℚ)<q := by exact_mod_cast hq
  have l0 : (0:ℚ)<leftD i := by exact_mod_cast data.1
  have r0 : (0:ℚ)<rightD i := by exact_mod_cast data.2.1
  have a : leftN i*(q:ℤ)<p*leftD i := by exact_mod_cast (div_lt_div_iff₀ l0 q0).mp h.1
  have b : p*rightD i<rightN i*(q:ℤ) := by exact_mod_cast (div_lt_div_iff₀ q0 r0).mp h.2
  have u:=mul_le_mul_of_nonneg_right (show 1≤p*leftD i-leftN i*q by omega) data.2.1.le
  have v:=mul_le_mul_of_nonneg_right (show 1≤rightN i*q-p*rightD i by omega) data.1.le
  have w:=congrArg (fun k:ℤ => k*(q:ℤ)) data.2.2.1
  have z : (q:ℤ)≤cap i := by exact_mod_cast bound
  nlinarith [data.2.2.2]
private lemma nearest (i : I) (p : ℤ) (q : ℕ) (hq : 0 < q) (hcap : q ≤ cap i)
    (ne : (p : ℚ) / q ≠ near i) : |alpha - (near i:ℝ)| < |alpha - (p:ℝ) / q| := by
  have br:=initial; have f:=separate i p q hq hcap
  have a : leftQ i < initialLo := (by decide +kernel : ∀ i, leftQ i < initialLo) i
  have b : initialHi<rightQ i := (by decide +kernel : ∀ i, initialHi<rightQ i) i
  have a' : (leftQ i:ℝ)<alpha := lt_trans (by exact_mod_cast a) br.1
  have b' : alpha<(rightQ i:ℝ) := lt_trans br.2 (by exact_mod_cast b)
  let r:ℚ:=(p:ℚ)/q
  have cast : (r:ℝ)=(p:ℝ)/q := by dsimp [r]; push_cast; rfl
  rw [←cast]; by_cases pick:i=0 ∨ i=2
  · rw [near,ite_eq_left pick] at ne ⊢
    have mid : leftQ i+rightQ i<2*initialLo :=
      (by decide +kernel : ∀ i:I,(i=0 ∨ i=2) → leftQ i+rightQ i<2*initialLo) i pick
    have mid' : (leftQ i:ℝ)+(rightQ i:ℝ)<2*(initialLo:ℝ) := by exact_mod_cast mid
    rcases f with low|hi
    · have z : (r:ℝ)≤leftQ i := by dsimp [r]; exact_mod_cast low
      rw [abs_of_nonpos (by linarith : alpha-(rightQ i:ℝ)≤0),abs_of_nonneg (by linarith)]
      linarith [br.1]
    · have z : (rightQ i:ℝ)<r := by dsimp [r]; exact_mod_cast lt_of_le_of_ne hi (Ne.symm ne)
      rw [abs_of_nonpos (by linarith : alpha-(rightQ i:ℝ)≤0),abs_of_nonpos (by linarith)]; linarith
  · rw [near,ite_eq_right pick] at ne ⊢
    have mid : 2*initialHi<leftQ i+rightQ i :=
      (by decide +kernel : ∀ i:I,¬(i=0 ∨ i=2) → 2*initialHi<leftQ i+rightQ i) i pick
    have mid' : 2*(initialHi:ℝ)<(leftQ i:ℝ)+(rightQ i:ℝ) := by exact_mod_cast mid
    rcases f with low|hi
    · have z : (r:ℝ)<leftQ i := by dsimp [r]; exact_mod_cast lt_of_le_of_ne low ne
      rw [abs_of_nonneg (by linarith : 0≤alpha-(leftQ i:ℝ)),abs_of_nonneg (by linarith)]; linarith
    · have z : (rightQ i:ℝ)≤r := by dsimp [r]; exact_mod_cast hi
      rw [abs_of_nonneg (by linarith : 0≤alpha-(leftQ i:ℝ)),abs_of_nonpos (by linarith)]
      linarith [br.2]
end FriendlyRadicals
open FriendlyRadicals

/-- **Best rational approximations to the sum of two square roots.**
For $x=\sqrt2+\sqrt3$ and $N=31462643699419723423291350657155704455124$ one has
$|x-N/10^{40}|<10^{-40}$. Its first forty regular continued-fraction quotients are
$3,6,1,5,7,1,1,4,1,38,43,1,3,2,1,1,1,1,2,4,1,4,5,1,5,1,7,22,2,5,1,1,2,1,1,31,2,1,1,3$:
in Mathlib's `GenContFract.of x` these are the integer part `h` and the first 39 partial
denominators. The convergent formed from these forty quotients (index 39 of `nums` and `dens`)
has numerator $45477385440835578540$ and denominator $14454406907221955387$.
Among all rational numbers with positive denominator at most $100,10^4,10^6,10^8$,
the unique nearest values are respectively $129/41,10949/3480,425032/135091$ and
$241985545/76912019$.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 47, exercise 47.3, pp. 422–423](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=13). -/
public theorem best_rational_approximations_to_the_sum_of_two_square_roots :
    |alpha-(decimalNumerator:ℝ)/10^40|<1/(10:ℝ)^40 ∧
    (GenContFract.of alpha).h = digit 0 ∧
    (∀ n : Fin 39, (GenContFract.of alpha).partDens.get? n.val = some (digit n.succ : ℝ)) ∧
    (GenContFract.of alpha).nums 39 = 45477385440835578540 ∧
    (GenContFract.of alpha).dens 39 = 14454406907221955387 ∧
    (∀ i:I, ∃ (p:ℤ) (q:ℕ), 0<q ∧ q≤cap i ∧ (p:ℚ)/q=near i) ∧
    (∀ (i:I) (p:ℤ) (q:ℕ), 0<q → q≤cap i → (p:ℚ)/q≠near i → |alpha-(near i:ℝ)|
      < |alpha-(p:ℝ)/q|) := by
  have c40 : (continuant 40).1 = (45477385440835578540, 14454406907221955387) := by
    decide +kernel
  have k := (contsEq 39 le_rfl).2
  rw [c40] at k
  refine ⟨dec, ?_, fun n ↦ ?_, ?_, ?_, ?_, nearest⟩
  · rw [GenContFract.of_h_eq_floor]; exact_mod_cast actual 0
  · exact GenContFract.partDen_eq_s_b (sEq n.val n.isLt)
  · rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, k]; norm_num
  · rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, k]; norm_num
  intro i; fin_cases i
  · exact ⟨129,41,by decide,by decide,by decide +kernel⟩
  · exact ⟨10949,3480,by decide,by decide,by decide +kernel⟩
  · exact ⟨425032,135091,by decide,by decide,by decide +kernel⟩
  · exact ⟨241985545,76912019,by decide,by decide,by decide +kernel⟩
end MetaMathlibExt
