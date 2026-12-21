/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Justesen
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Two serial Reed–Solomon stages with a fixed binary inner code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for a fully explicit asymptotically good code from two outer
Reed–Solomon layers and an ensemble inner code. Here serial encoding, a finite Wozencraft search
and uniform rate/distance bounds are proved; the cost of supplying fields and identifications is
not bounded. -/

namespace Cslib.CodingTheory.TwoStageRS

open Module Polynomial Finset Justesen
local notation "B" => ZMod 2

private noncomputable def rs {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (k : ℕ) :
    (Fin k → K) →ₗ[K] (Fin n → K) :=
  ((ReedSolomon.encodeLin x).domRestrict (degreeLT K k)).comp (degreeLTEquiv K k).symm.toLinearMap

private lemma ev {S : Type*} [Field S] {d m : ℕ} (z : Fin m → S) (v : Fin d → S) (i : Fin m) :
    rs z d v i = ∑ h, v h * z i ^ h.val := by
  let f := (degreeLTEquiv S d).symm v
  have h := eval_eq_sum_degreeLTEquiv f.property (z i)
  change f.val.eval (z i) = ∑ h, degreeLTEquiv S d f h * z i ^ h.val at h
  change f.val.eval (z i) = _
  simpa only [f, LinearEquiv.apply_symm_apply] using h

private lemma rs_weight {K : Type*} [Field K] [DecidableEq K] {n k : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (hk : k ≤ n) (c : Fin k → K) (hc : c ≠ 0) :
    n - k + 1 ≤ hammingNorm (rs x k c) := by
  let f := (degreeLTEquiv K k).symm c
  exact ReedSolomon.le_hammingNorm_encode hx hk
    (fun hz ↦ (degreeLTEquiv K k).symm.map_ne_zero_iff.mpr hc (Subtype.ext hz))
    (mem_degreeLT.mp f.property)

private lemma block_weight {ι κ S : Type*} [Fintype ι] [Fintype κ] [Zero S] [DecidableEq S]
    {A : Type*} [Zero A] [DecidableEq A] (u : ι → A) (g : A → κ → S) (d : ℕ)
    (hd : ∀ a ≠ 0, d ≤ hammingNorm (g a)) :
    hammingNorm u * d ≤ hammingNorm (fun z : ι × κ ↦ g (u z.1) z.2) := by
  change (univ.filter (fun i ↦ u i ≠ 0)).card * d ≤ _
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i ↦ u i ≠ 0), hammingNorm (g (u i)) :=
      sum_le_sum fun i hi ↦ hd _ (mem_filter.mp hi).2
    _ ≤ ∑ i, hammingNorm (g (u i)) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by simp)
    _ = _ := by simp only [hammingNorm, card_filter, Fintype.sum_prod_type]

variable {H F : Type*} [Field H] [Field F] [Algebra B H] [Algebra B F]
variable {N n K k l : ℕ}

/-- **Binary linear encoder with two serial polynomial evaluations.** Over binary extension
fields $H,F$, take evaluation lists $x$ of length $N$ over $H$ and $y$ of length $n$ over
$F$. The $K$ outer coefficients belong to $H$. A binary linear equivalence $e:H≃F^k$
regroups each outer evaluation into $k$ middle coefficients. After middle evaluation apply
one fixed binary linear encoder $g:F→\mathbb F_2^l$ at every position. The result is one
binary word indexed by $Nnl$ triples, with no position-dependent choice of inner code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for two RS layers followed by one selected inner code. Here
a binary linear map regroups each outer symbol into all the coefficients of its middle
polynomial and the same inner encoder is used everywhere. -/
public noncomputable def encode (x : Fin N → H) (y : Fin n → F) (K : ℕ)
    (e : H ≃ₗ[B] (Fin k → F)) (g : F →ₗ[B] (Fin l → B)) :
    (Fin K → H) →ₗ[B] (Fin N × (Fin n × Fin l) → B) :=
  LinearMap.pi fun z ↦ (LinearMap.proj z.2.2).comp (g.comp ((LinearMap.proj z.2.1).comp
    (((rs y k).restrictScalars B).comp (e.toLinearMap.comp ((LinearMap.proj z.1).comp
      ((rs x K).restrictScalars B))))))

/-- **Coordinates of the serial encoder.** Given the two field node lists, a binary linear
regrouping $e:H≃F^k$, a binary inner map $g$ of length $l$, and outer message coefficients
$c_h$ for $h<K$, first form $z=\sum_h c_h x_i^h$. The output bit at $(i,j,b)$ equals bit $b$
of $g(\sum_h e(z)_h y_j^h)$. Thus the middle polynomial generally differs at each outer
position, whereas the binary map is fixed across both evaluation layers.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, specifies the kinds of constituent codes, not their individual
output bits. Here the coordinate formula proves that outer evaluation precedes regrouping,
middle evaluation and the common binary inner map. -/
public theorem encode_apply (x : Fin N → H) (y : Fin n → F) (e : H ≃ₗ[B] (Fin k → F))
    (g : F →ₗ[B] (Fin l → B)) (c : Fin K → H) (i : Fin N) (j : Fin n) (b : Fin l) :
    encode x y K e g c (i,j,b) =
      g (∑ h, e (∑ v, c v * x i ^ v.val) h * y j ^ h.val) b := by
  change g (rs y k (e (rs x K c i)) j) b = _
  rw [ev, ev]

/-- **Injectivity, rank and distance for the three serial layers.** Let $H$ and $F$ be
finite-dimensional binary extension fields. Take $N$ distinct outer points in $H$ and $n$
distinct middle points in $F$, with $K\le N$, $k\le n$. Use a binary linear equivalence
$H\simeq F^k$ and a fixed binary linear encoder on $F$ whose nonzero inputs have weight
at least $d>0$. Serial encoding is injective with binary rank $Kk\dim_2 F$. Multiplying
$d$ by the two factors $1+N-K$ and $1+n-k$ gives a lower bound on its minimum distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for an asymptotically good concatenation. Here for distinct
node lists the finite encoder is injective, has binary rank Kk dim₂F, and has distance at least
d(N−K+1)(n−k+1), not necessarily equal to this product. -/
public theorem parameters [Module.Finite B H] [Module.Finite B F] (x : Fin N → H) (y : Fin n → F)
    (hx : Function.Injective x) (hy : Function.Injective y) (hK : K ≤ N) (hk : k ≤ n)
    (e : H ≃ₗ[B] (Fin k → F)) (g : F →ₗ[B] (Fin l → B)) {d : ℕ} (hd : 0 < d)
    (hg : ∀ a ≠ 0, d ≤ hammingNorm (g a)) :
    let E := encode x y K e g
    Function.Injective E ∧ finrank B E.range = K * (k * finrank B F) ∧
      ((N - K + 1) * (n - k + 1) * d : ℕ) ≤ LinearCode.minDist E.range := by
  classical
  intro E
  let M (a : H) (ij : Fin n × Fin l) := g (rs y k (e a) ij.1) ij.2
  have hm (a : H) (ha : a ≠ 0) : (n - k + 1) * d ≤ hammingNorm (M a) :=
    (Nat.mul_le_mul_right d (rs_weight hy hk _ (e.map_ne_zero_iff.mpr ha))).trans
      (block_weight _ g d hg)
  have hw (u : Fin K → H) (hu : u ≠ 0) : (N - K + 1) * (n - k + 1) * d ≤ hammingNorm (E u) := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (rs_weight hx hK _ hu)).trans (block_weight _ M _ hm)
  have hi : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hz
    by_contra hn
    have h := hw u hn
    rw [hz, hammingNorm_zero] at h
    exact (not_le_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hd)) h
  refine ⟨hi, ?_, ?_⟩
  · have hr := e.finrank_eq
    simp only [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul] at hr
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype]; simp [hr]
  · rw [LinearCode.minDist_eq_minWeight]
    apply LinearCode.le_minWeight_iff.mpr
    rintro _ ⟨u, rfl⟩ hn
    exact_mod_cast hw u (fun he ↦ hn (he ▸ map_zero _))

/-- **Rate factors across both regroupings.** For two injective RS node lists over binary
extensions $H,F$ of finite binary dimension, use $K≤N$ outer coefficients and $k≤n$ middle
coefficients. Given a binary linear regrouping $H≃F^k$ and one inner binary encoder of
length $l$ with nonzero weights at least $d>0$, the rank-to-length ratio is the product of
the two RS rates and the binary inner rate when all lengths are positive. The division
identity also holds for Lean's convention $a/0=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for positive asymptotic rate in the two-RS construction.
Here rank divided by length is exactly the product of three constituent rates; its division
formula uses zero division by convention at degenerate lengths. -/
public theorem rate [Module.Finite B H] [Module.Finite B F] (x : Fin N → H) (y : Fin n → F)
    (hx : Function.Injective x) (hy : Function.Injective y) (hK : K ≤ N) (hk : k ≤ n)
    (e : H ≃ₗ[B] (Fin k → F)) (g : F →ₗ[B] (Fin l → B)) {d : ℕ} (hd : 0 < d)
    (hg : ∀ a ≠ 0, d ≤ hammingNorm (g a)) :
    (finrank B (encode x y K e g).range : ℚ) / (N * n * l) =
      ((K : ℚ) / N) * ((k : ℚ) / n) * ((finrank B F : ℚ) / l) := by
  rw [(parameters x y hx hy hK hk e g hd hg).2.1]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

-- Tilt the binomial sum by four: each term with i < r receives at least 4^(15r),
-- while the entire weighted sum is (1+4)^(16r). The last comparison is numerical.
private lemma volume {r : ℕ} (hr : 0 < r) :
    ∑ i ∈ range r, (16 * r).choose i < 2 ^ (8 * r) - 1 := by
  let n := 16 * r
  let W := ∑ i ∈ range r, n.choose i
  have h : 4 ^ (15 * r) * W ≤ 5 ^ n := by
    change 4 ^ (15 * r) * (∑ i ∈ range r, n.choose i) ≤ _
    rw [mul_sum, show (5 : ℕ) = 1 + 4 by decide, add_pow]
    simp only [one_pow, one_mul, Nat.cast_id]
    apply le_trans (sum_le_sum (g := fun i ↦ 4 ^ (n - i) * n.choose i) ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [n]; omega)) (by simp))
    intro i hi
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by decide) (by simp only [mem_range] at hi; dsimp [n]; omega)
  have hW : W ≤ 200 ^ r := by
    apply Nat.le_of_mul_le_mul_left (c := 4 ^ (15 * r)) _ (by positivity)
    refine h.trans ?_
    change 5 ^ (16 * r) ≤ 4 ^ (15 * r) * 200 ^ r
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  have h₁ := Nat.pow_lt_pow_left (by decide : 200 < 255) hr.ne'
  have h₂ := Nat.pow_lt_pow_left (by decide : 255 < 2^8) hr.ne'
  change W < 2 ^ (8 * r) - 1
  rw [pow_mul]; omega

/-- **A good fixed slope exists in a finite Wozencraft ensemble.** For $r>0$, let $F$ be a
field with a binary linear identification $φ$ with $8r$ bits. At least one nonzero slope $u$
gives every nonzero $a$ a word $(φ(a),φ(ua))$ of weight at least $r$. There are $2^{8r}-1$
slopes. Distinct failing slopes have distinct low-weight witnesses, too many to fit in the
binary ball of radius $r-1$ and length $16r$; here $r-1≥0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, proposes selecting a code from an exponentially large ensemble,
for example Wozencraft’s. Here a binary dimension 8r guarantees a nonzero fixed slope of minimum
weight at least r at length 16r, by a finite low-weight count. -/
public theorem good_slope {r : ℕ} (hr : 0 < r) (φ : F ≃ₗ[B] (Fin (8 * r) → B)) :
    Nat.card Fˣ = 2^(8 * r) - 1 ∧ ∃ u : Fˣ, ∀ a ≠ 0,
      r ≤ hammingNorm (wozencraftEncode φ.toAddEquiv u a) := by
  classical
  have hc : Nat.card F = 2^(8 * r) := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hu : Nat.card Fˣ = 2^(8 * r) - 1 := (Nat.card_units F).trans (congrArg (· - 1) hc)
  refine ⟨hu, ?_⟩
  let := Fintype.ofEquiv (Fin (8 * r) → B) φ.toEquiv.symm
  by_contra! h
  choose a ha hlow using h
  let g (u : Fˣ) := wozencraftEncode φ.toAddEquiv u (a u)
  have hi : Function.Injective g := fun u v he ↦
    ((wozencraftEncode_eq_iff φ.toAddEquiv).mp he).2.resolve_left (ha u)
  let S := Hamming.ball (0 : Fin (8 * r + 8 * r) → B) (r - 1)
  have hle : (univ : Finset Fˣ).card ≤ S.card := card_le_card_of_injOn g (fun u _ ↦ by
    apply Hamming.mem_ball.mpr; rw [hammingDist_comm, hammingDist_zero_right]
    have := hlow u
    change hammingNorm (wozencraftEncode φ.toAddEquiv u (a u)) ≤ r - 1
    omega) hi.injOn
  simp only [card_univ, ← Nat.card_eq_fintype_card, hu] at hle
  rw [show S.card = ∑ i ∈ range r, (16 * r).choose i by
    simp only [S, Hamming.card_ball, Fintype.card_fin, ZMod.card, Nat.reduceSub, one_pow, mul_one,
      Nat.sub_add_cancel hr, show 8 * r + 8 * r = 16 * r by omega]] at hle
  exact (volume hr).not_ge hle

/-- **Finite slope search.** Fix a finite binary extension $F$ with decidable equality, a
binary coordinate map $φ$ of dimension $s$, a weight threshold $d$, and a list of $L$ slopes
given as an enumeration of $F^×$. Test the same proposed slope on all nonzero messages.
Return the first slope that passes, or none if the ensemble contains no such slope.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for selection of a suitable inner code as part of a fully
explicit family. Here a finite search on a supplied enumeration tests every nonzero message and
returns the first passing slope, or none. -/
@[expose] public def selectSlope [Fintype F] [DecidableEq F] {s L : ℕ} (φ : F ≃ₗ[B] (Fin s → B))
    (u : Fin L ≃ Fˣ) (d : ℕ) : Option Fˣ :=
  (List.ofFn u).find? fun v ↦
    decide (∀ a : F, a ≠ 0 → d ≤ hammingNorm (wozencraftEncode φ.toAddEquiv v a))

/-- **The finite search succeeds on the chosen schedule.** For any positive $r$, any finite
field with a binary coordinate map of size $8r$, and any enumeration of its $2^{8r}-1$
nonzero slopes, the search finds one whose nonzero messages all have weight at least $r$.
The enumeration and field arithmetic are inputs; no time bound for finding them is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for a fully explicit construction. Here for r>0 and supplied
8r-bit coordinates and slope enumeration, the search returns a qualifying slope; this is
correctness, not a time bound for obtaining the data. -/
public theorem selectSlope_spec [Fintype F] [DecidableEq F] {r L : ℕ} (hr : 0 < r)
    (φ : F ≃ₗ[B] (Fin (8 * r) → B)) (u : Fin L ≃ Fˣ) :
    ∃ v, selectSlope φ u r = some v ∧
      ∀ a ≠ 0, r ≤ hammingNorm (wozencraftEncode φ.toAddEquiv v a) := by
  cases h : selectSlope φ u r with
  | none =>
    obtain ⟨v, hv⟩ := (good_slope hr φ).2
    exact False.elim ((List.find?_eq_none.mp h) v (List.mem_ofFn.mpr (u.surjective v))
      (decide_eq_true hv))
  | some v =>
    unfold selectSlope at h
    have hv := List.find?_some h
    exact ⟨v, rfl, of_decide_eq_true hv⟩

/-- **Uniformly good binary family.** For each $r>0$, set $s=8r$ and $k=2^{s-1}$. Use the
field of $2^s$ elements in the middle and the field of $2^{sk}$ elements outside. Set
$K=2^{sk-1}$; both exponents subtract one from a positive integer. The two full-length RS
encoders have rates $1/2$, and the same length-$2s$ Wozencraft encoder is used everywhere.
There are node enumerations, binary regroupings and a slope giving block length $L≥r$, binary
rate exactly $1/8$ and relative distance at least $1/64$. Lengths are therefore unbounded.
The choices are finite-dimensional; this result does not bound their computational cost.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for full explicitness and asymptotic goodness. Here a chosen
field-size schedule and one good slope per length give unbounded binary lengths, rate exactly
1/8 and relative distance at least 1/64; the field and basis choices do not establish full
explicitness. -/
public theorem family (r : ℕ) (hr : 0 < r) :
    let s := 8 * r
    let k := 2 ^ (s - 1)
    let K := 2 ^ (s * k - 1)
    let F := GaloisField 2 s
    let H := GaloisField 2 (s * k)
    ∃ (x : Fin (2 * K) ≃ H) (y : Fin (2 * k) ≃ F) (e : H ≃ₗ[B] (Fin k → F))
      (φ : F ≃ₗ[B] (Fin s → B)) (u : Fˣ),
      let E := encode x y K e ((wozencraftEncode φ.toAddEquiv u).toZModLinearMap 2)
      let L := Fintype.card (Fin (2 * K) × (Fin (2 * k) × Fin (s + s)))
      r ≤ L ∧ 8 * finrank B E.range = L ∧ (L : ℕ∞) ≤ 64 * LinearCode.minDist E.range := by
  classical
  intro s k K F H
  have hs : 0 < s := by dsimp [s]; omega
  have hk : 0 < k := Nat.two_pow_pos _
  have hK : 0 < K := Nat.two_pow_pos _
  have hsk := Nat.mul_pos hs hk
  have half (v : ℕ) (hv : 0 < v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ']
  have hcF : Nat.card F = 2 * k := (GaloisField.card 2 s hs.ne').trans (half s hs)
  have hcH : Nat.card H = 2 * K := (GaloisField.card 2 (s * k) hsk.ne').trans (half _ hsk)
  let x := ((Finite.equivFin H).trans (finCongr hcH)).symm
  let y := ((Finite.equivFin F).trans (finCongr hcF)).symm
  have hf : finrank B F = s := GaloisField.finrank 2 hs.ne'
  let φ := LinearEquiv.ofFinrankEq F (Fin s → B) (hf.trans (Module.finrank_fin_fun B).symm)
  let e := LinearEquiv.ofFinrankEq H (Fin k → F) (R := B) (by
    rw [show finrank B H = s * k from GaloisField.finrank 2 hsk.ne', finrank_pi_fintype]
    simp [hf, Nat.mul_comm])
  let := Fintype.ofFinite F
  let slopes := ((Finite.equivFin Fˣ).trans (finCongr (good_slope hr φ).1)).symm
  obtain ⟨u, _, hu⟩ := selectSlope_spec hr φ slopes
  let g := (wozencraftEncode φ.toAddEquiv u).toZModLinearMap 2
  let E := encode x y K e g
  have hp := parameters x y x.injective y.injective (K := K) (by omega) (by omega) e g hr hu
  have hdim : finrank B E.range = K * (k * s) := hp.2.1.trans (by rw [hf])
  have hd : ((K + 1) * (k + 1) * r : ℕ) ≤ LinearCode.minDist E.range := by
    simpa only [show 2 * K - K = K by omega, show 2 * k - k = k by omega] using hp.2.2
  refine ⟨x, y, e, φ, u, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  change r ≤ _ ∧ 8 * finrank B E.range = _ ∧ _
  rw [hdim]
  have hlen : 2 * K * (2 * k * (s + s)) = 64 * (K * k * r) := by dsimp [s]; ring
  refine ⟨?_, by ring, ?_⟩
  · rw [hlen]; nlinarith [Nat.le_mul_of_pos_left r hk, Nat.le_mul_of_pos_left (k * r) hK,
      Nat.mul_assoc K k r]
  · rw [hlen, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
    exact (ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.le_succ K) (Nat.le_succ k)))).trans hd

end Cslib.CodingTheory.TwoStageRS
