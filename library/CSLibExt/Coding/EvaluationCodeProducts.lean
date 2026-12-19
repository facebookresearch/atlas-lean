/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GeneralizedReedSolomon
public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic

/-!
# Coordinatewise products of weighted evaluation codes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan defines full-field Reed–Solomon
evaluation and gives its distance and list-decoding properties. The weighted product formula on
chosen sites and the dimension calculations are proved here.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon.Products

open Module Polynomial Finset LinearCode
variable {F : Type*} [Field F] {n : ℕ}
local notation "W" => (Fin n → F)

/-- **Evaluation followed by coordinate scaling.**
For $n$ sites in a field $F$, multiply each coordinate of the ordinary Reed–Solomon code
of cutoff $k$ by its given multiplier. Positive length, distinctness and invertibility
are not needed to define the image. When every multiplier is a unit, this is the generalized
Reed–Solomon code with those multipliers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; this extends the source's full-field, unweighted evaluation to
a scaled list of sites. -/
noncomputable def weighted (a v : Fin n → F) (k : ℕ) : LinearCode F (Fin n) :=
  (code a k).map (LinearMap.mulLeft F v)

/-- **Unit multipliers give the generalized Reed–Solomon code.**
For any $n$ sites in a field $F$, any cutoff $k$ and any $n$ field units $u_i$, the weighted
evaluation code with multipliers $u_i$ equals the generalized Reed–Solomon code with the same
sites, cutoff and multipliers. Neither distinct sites nor positive length is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; the source's evaluation code is unweighted, and this
identification of the two weighted definitions is proved here. -/
theorem weighted_units (a : Fin n → F) (u : Fin n → Fˣ) (k : ℕ) :
    weighted a (fun i ↦ (u i : F)) k = GeneralizedReedSolomon.code a k u := by
  unfold weighted GeneralizedReedSolomon.code
  congr 1

/-- **Product cutoff, including the zero message space.**
For two natural degree cutoffs return zero if either one is zero; otherwise return their
sum less one. No clipping to the number of coordinates takes place in this definition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; this bookkeeping for strict degree cutoffs and their products
is local. -/
def cutoff (k l : ℕ) := if k = 0 ∨ l = 0 then 0 else k + l - 1

/-- **Weighted codeword membership.**
At any $n$ sites over a field, membership means there is one polynomial of degree below
$k$ whose evaluations times the specified multipliers give the word. The zero polynomial
is included even for $k=0$. Neither multipliers nor sites are required to be distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; the polynomial witness is the source's evaluation convention
with the local coordinate scaling. -/
theorem membership (a v x : W) (k : ℕ) : x ∈ weighted a v k ↔
    ∃ p : F[X], p.degree < k ∧ v * encode a p = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩; obtain ⟨p, hp, rfl⟩ := mem_code.mp hy; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, encode_mem_code a hp, rfl⟩

private lemma emb (a v : W) (p : F[X]) {k : ℕ} (h : p.degree < k) :
    v * encode a p ∈ weighted a v k := (membership ..).mpr ⟨p, h, rfl⟩
private lemma zero_cut (a v : W) : weighted a v 0 = ⊥ := by
  apply eq_bot_iff.mpr; intro x hx; obtain ⟨p, hp, rfl⟩ := (membership ..).mp hx
  have h : p = 0 := by by_contra ne; rw [degree_eq_natDegree ne] at hp; norm_cast at hp
  change v * encode a p = 0; subst p; funext i; simp [encode]

/-- **Two-product representation without splitting polynomials over the field.**
Fix two lists of multipliers at the same $n$ sites in $F$. For positive cutoffs $k+1,l+1$,
every word of the scaled evaluation code of cutoff $k+l+1$ is a sum of two pure coordinate
products from the given factors. Division by the monic $X^k$ separates low powers from
the shifted quotient. This also works at $k=0$ and does not require distinct sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; the two-product decomposition for arbitrary sites and
multipliers is proved here, not in the source. -/
theorem two_products (a v w z : W) (k l : ℕ) (hz : z ∈ weighted a (v * w) (k + l + 1)) :
    ∃ x₁ ∈ weighted a v (k + 1), ∃ y₁ ∈ weighted a w (l + 1),
    ∃ x₂ ∈ weighted a v (k + 1), ∃ y₂ ∈ weighted a w (l + 1), z = x₁ * y₁ + x₂ * y₂ := by
  obtain ⟨p, hp, rfl⟩ := (membership ..).mp hz
  let m := (X : F[X]) ^ k; have hm : m.Monic := monic_X_pow _
  have deg : p.natDegree ≤ k + l := by
    by_cases ne : p = 0
    · simp [ne]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt ne).mpr hp)
  have remdeg := degree_modByMonic_lt p hm; rw [show m.degree = k from degree_X_pow _] at remdeg
  have qdeg : (p /ₘ m).degree < ↑(l + 1) := degree_le_natDegree.trans_lt (by
    rw [natDegree_divByMonic p hm, show m.natDegree = k from natDegree_X_pow k]
    exact_mod_cast (by omega : p.natDegree - k < l + 1))
  refine ⟨_, emb a v (p %ₘ m) (remdeg.trans (by exact_mod_cast Nat.lt_succ_self k)),
    _, emb a w 1 (by rw [degree_one]; exact_mod_cast Nat.zero_lt_succ l),
    _, emb a v m (by rw [show m.degree = k from degree_X_pow _]; exact_mod_cast Nat.lt_succ_self k),
    _, emb a w (p /ₘ m) qdeg, ?_⟩
  funext i; have h := congrArg (eval (a i)) (modByMonic_add_div p m)
  simp only [eval_add, eval_mul] at h; simp only [Pi.add_apply, Pi.mul_apply, encode, eval_one]
  linear_combination -(v i * w i) * h

/-- **Exact Schur product of two scaled Reed–Solomon codes.**
For any field and two multiplier vectors on the same $n$ evaluation sites, the span of
all products equals the evaluation code with multiplied multipliers and the combined
cutoff. For positive $k,l$ this cutoff is $k+l-1$; if either cutoff is zero the product
is the zero subspace. Distinct sites and nonzero multipliers are needed for the usual
GRS parameters below, but neither hypothesis is used by the product identity itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; the source treats an unscaled
full-field code. Equality of the coordinatewise product span with this new evaluation space is
proved here. -/
theorem product (a v w : W) (k l : ℕ) :
    weighted a v k * weighted a w l = weighted a (v * w) (cutoff k l) := by
  cases k with
  | zero => simp [cutoff, zero_cut, ← Submodule.zero_eq_bot]
  | succ k =>
    cases l with
    | zero => simp [cutoff, zero_cut, ← Submodule.zero_eq_bot]
    | succ l =>
      rw [show cutoff (k + 1) (l + 1) = k + l + 1 by simp [cutoff]; omega]
      apply le_antisymm
      · apply Submodule.mul_le.mpr; intro x hx y hy
        obtain ⟨p, hp, rfl⟩ := (membership ..).mp hx; obtain ⟨q, hq, rfl⟩ := (membership ..).mp hy
        apply (membership ..).mpr; refine ⟨p * q, ?_, ?_⟩
        · rcases eq_or_ne p 0 with rfl | a
          · simp
          rcases eq_or_ne q 0 with rfl | b
          · simp
          rw [degree_mul, degree_eq_natDegree a, degree_eq_natDegree b]
          have u := (natDegree_lt_iff_degree_lt a).mpr hp
          have z := (natDegree_lt_iff_degree_lt b).mpr hq
          exact_mod_cast (by omega : p.natDegree + q.natDegree < k + l + 1)
        · funext i; simp [encode, Pi.mul_apply, mul_mul_mul_comm]
      · intro z hz; obtain ⟨x, hx, y, hy, b, hb, c, hc, rfl⟩ := two_products a v w z k l hz
        exact Submodule.add_mem _ (Submodule.mul_mem_mul hx hy) (Submodule.mul_mem_mul hb hc)

/-- **Coordinatewise product span of two generalized Reed–Solomon codes.**
For any $n$ sites in a field and two lists of $n$ unit multipliers $u,u'$, the span of all
coordinatewise products of a word of the generalized Reed–Solomon code with cutoff $k$ and
multipliers $u$ and a word of the one with cutoff $l$ and multipliers $u'$ is the generalized
Reed–Solomon code with cutoff `cutoff k l` and multipliers $u_iu'_i$: for positive $k,l$ the
cutoff is $k+l-1$, and if either cutoff is zero the span is the zero subspace. Distinct sites
are not assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; the source treats an unscaled
full-field code. This product identity is proved here. -/
theorem generalizedReedSolomon_product (a : W) (u u' : Fin n → Fˣ) (k l : ℕ) :
    GeneralizedReedSolomon.code a k u * GeneralizedReedSolomon.code a l u' =
      GeneralizedReedSolomon.code a (cutoff k l) (u * u') := by
  rw [← weighted_units a u k, ← weighted_units a u' l, ← weighted_units a (u * u'), product]
  congr 1

private lemma mono (a : W) {k l : ℕ} (h : k ≤ l) : code a k ≤ code a l :=
  Submodule.map_mono (degreeLT_mono h)
private lemma clipped (a : W) (ha : Function.Injective a) (k : ℕ) :
    code a k = code a (min n k) := by
  by_cases h : k ≤ n
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega), show code a n = ⊤ from Submodule.eq_top_of_finrank_eq
      ((finrank_code ha le_rfl).trans (finrank_fin_fun F).symm)]
    apply eq_top_iff.mpr; convert mono a (show n ≤ k by omega) using 1
    symm; apply Submodule.eq_top_of_finrank_eq; rw [finrank_code ha le_rfl, finrank_fin_fun]
/-- **All cutoffs for distinct sites and invertible multipliers.**
For $n$ distinct elements of any field and $n$ nonzero multipliers, put $m=\min(n,k)$.
The weighted code has dimension $m$, and is the whole ambient space exactly if $k\ge n$.
For $m>0$ its absolute minimum distance is $n-m+1$. If $m=0$, including empty length,
the code has no distinct pair and its minimum distance in the extended naturals is infinity.
Decidable equality of field elements is needed only for the Hamming-distance API.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139 and Proposition 5.15(2), p. 140; the source gives relative
distance in the full-field case. The clipped arbitrary-site parameters for nonzero multipliers
are derived here, using the generalized Reed–Solomon parameters for positive $m$. -/
theorem parameters [DecidableEq F] (a v : W) (ha : Function.Injective a)
    (hv : ∀ i, v i ≠ 0) (k : ℕ) :
    let m := min n k; let B := weighted a v k
    finrank F B = m ∧ (B = ⊤ ↔ n ≤ k) ∧ B.minDist = if m = 0 then ⊤ else ↑(n - m + 1) := by
  intro m B
  let u (i : Fin n) : Fˣ := Units.mk0 (v i) (hv i)
  have clip : B = weighted a v m := by
    change (code a k).map _ = (code a m).map _; rw [clipped a ha k]
  have key : finrank F B = m ∧ B.minDist = if m = 0 then ⊤ else ↑(n - m + 1) := by
    split_ifs with zero
    · rw [clip, zero, zero_cut]
      refine ⟨finrank_bot F W, ?_⟩
      rw [minDist_eq_minWeight]; apply top_unique; apply le_minWeight_iff.mpr
      intro x hx ne; exact (ne ((Submodule.mem_bot F).mp hx)).elim
    · rw [clip, show weighted a v m = weighted a (fun i ↦ (u i : F)) m from rfl,
        weighted_units]
      exact GeneralizedReedSolomon.code_parameters ha u (Nat.pos_of_ne_zero zero) (min_le_left n k)
  refine ⟨key.1, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, key.2⟩
  · have d := key.1; rw [h, finrank_top, finrank_fin_fun] at d; exact min_eq_left_iff.mp d.symm
  · apply Submodule.eq_top_of_finrank_eq; rw [key.1, finrank_fin_fun]; exact min_eq_left h

/-- **Dimension, saturation and distance of the product span.**
At $n$ common distinct sites over any field, let each multiplier of both lists be nonzero.
The product has dimension $m=\min(n,k+l-1)$ for positive cutoffs, and zero dimension if
either cutoff is zero. Saturation means equality with the full word space. Distance is
absolute, using infinity for the singleton code; field decidable equality is for distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15(2), pp. 139–140; these concern unweighted
full-field evaluation/distance. The product and its saturation at arbitrary distinct sites are
local consequences. -/
theorem product_parameters [DecidableEq F] (a v w : W) (ha : Function.Injective a)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) (k l : ℕ) :
    let P := weighted a v k * weighted a w l; let m := min n (cutoff k l)
    finrank F P = m ∧ (P = ⊤ ↔ n ≤ cutoff k l) ∧ P.minDist = if m = 0 then ⊤ else ↑(n - m + 1) := by
  dsimp only; rw [product]; exact parameters a (v * w) ha (fun i ↦ mul_ne_zero (hv i) (hw i)) _

/-- **Rank after zero multipliers and repeated sites.**
For arbitrary $n$ sites in a field, discard coordinates whose multiplier is zero, then
count the *distinct values* of the remaining sites. If this count is $s$, the weighted
code has dimension $\min(s,k)$. Coordinates at the same active site may have different
multipliers; they do not supply additional degrees of freedom. No Hamming isometry is
claimed after merging such coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139; the source uses each field element once. This active-site rank
formula including collisions and zeros is proved here. -/
theorem active_rank [DecidableEq F] (a v : W) (k : ℕ) :
    let S := (univ.filter fun i ↦ v i ≠ 0).image a
    finrank F (weighted a v k) = min S.card k := by
  intro S; let e : S ≃ Fin S.card := equivFinOfCardEq rfl
  let β (j : Fin S.card) := (e.symm j).val
  have inj : Function.Injective β := Subtype.val_injective.comp e.symm.injective
  have mem i (hi : v i ≠ 0) : a i ∈ S := mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  let T : (Fin S.card → F) →ₗ[F] W := LinearMap.pi fun i ↦
    if h : v i ≠ 0 then v i • LinearMap.proj (e ⟨a i, mem i h⟩) else 0
  have commute (p : F[X]) : T (encode β p) = v * encode a p := by
    funext i; by_cases h : v i = 0 <;> simp [T, h, encode, β]
  have TJ : Function.Injective T := by
    intro x y xy; funext j
    obtain ⟨i, hi, eq⟩ := mem_image.mp (e.symm j).property
    have hv := (mem_filter.mp hi).2
    have same : e ⟨a i, mem i hv⟩ = j := e.eq_symm_apply.mp (Subtype.ext eq)
    have h := congrFun xy i; simpa [T, hv, same] using h
  have image : weighted a v k = (code β k).map T := by
    ext x; rw [membership]; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, encode_mem_code β hp, commute p⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨p, hp, rfl⟩ := mem_code.mp hy; exact ⟨p, hp, (commute p).symm⟩
  rw [image, ← ((code β k).equivMapOfInjective T TJ).finrank_eq, clipped β inj k]
  exact finrank_code inj (min_le_left ..)

/-- **Attainable positive weights in the presence of site collisions.**
For arbitrary $n$ sites and multipliers over a field with decidable equality, a positive
weight $h$ occurs at cutoff $k$ exactly when deleting all coordinates above some set of
fewer than $k$ distinct active sites leaves $h$ active coordinates. In particular the
smallest positive weight can depend on fiber sizes, not just the active rank. By `product`
the same criterion applies at the combined cutoff with multiplied multipliers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Proposition 5.15(2), p. 140; the source bounds zeros on distinct field sites.
Attainability for repeated sites with arbitrary coordinate weights is proved here. -/
theorem positive_weights [DecidableEq F] (a v : W) (k h : ℕ) (hh : 0 < h) :
    let A := univ.filter fun i ↦ v i ≠ 0
    (∃ z ∈ weighted a v k, hammingNorm z = h) ↔
      ∃ T ⊆ A.image a, T.card < k ∧ (A.filter fun i ↦ a i ∉ T).card = h := by
  intro A; constructor
  · rintro ⟨z, hz, hwt⟩; obtain ⟨p, hp, rfl⟩ := (membership ..).mp hz
    have ne : p ≠ 0 := by
      rintro rfl; have e : encode a (0 : F[X]) = 0 := by funext i; simp [encode]
      simp [e] at hwt; omega
    let T := (A.image a).filter fun x ↦ p.eval x = 0
    have sub : T ⊆ p.roots.toFinset := fun x hx ↦ Multiset.mem_toFinset.mpr
      ((mem_roots ne).mpr (mem_filter.mp hx).2)
    refine ⟨T, filter_subset .., (card_le_card sub).trans_lt ?_, ?_⟩
    · exact (Multiset.toFinset_card_le _).trans_lt ((card_roots' p).trans_lt
        ((natDegree_lt_iff_degree_lt ne).mpr hp))
    · rw [← hwt]; unfold hammingNorm; congr 1; ext i
      by_cases hi : v i = 0
      · simp [A, hi]
      · have hit : a i ∈ A.image a := mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
        simp only [T, mem_filter, hit, true_and]; simp [A, hi, encode]
  · rintro ⟨T, _, ht, eq⟩; let p := ∏ b ∈ T, (X - C b : F[X])
    have mon : p.Monic := monic_prod_of_monic T _ (fun b _ ↦ monic_X_sub_C b)
    have deg : p.natDegree = T.card := by
      dsimp only [p]; rw [natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b)]; simp
    refine ⟨_, emb a v p ((natDegree_lt_iff_degree_lt mon.ne_zero).mp (deg ▸ ht)), ?_⟩
    rw [← eq]; unfold hammingNorm; congr 1; ext i
    simp [A, encode, p, eval_prod, prod_eq_zero_iff, sub_eq_zero]

/-- **Positive Schur powers and the first saturation test.**
At distinct common sites over a field use one nowhere-zero multiplier vector $v$ and a
positive message cutoff $k+1$. For a positive number $t+1$ of factors the new multiplier
is $v^{t+1}$ and the cutoff is $1+(t+1)k$. The power is the full word space iff that
cutoff reaches $n$; its dimension is clipped there. With $k=0$ a line stays a line for
positive length. Saturation is for the linear span, not necessarily the set of pure powers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; the positive product powers and
their saturation criterion are local consequences for scaled codes. -/
theorem powers (a v : W) (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) (k t : ℕ) :
    let B := weighted a v (k + 1) ^ (t + 1); let d := (t + 1) * k + 1
    B = weighted a (v ^ (t + 1)) d ∧ finrank F B = min n d ∧ (B = ⊤ ↔ n ≤ d) := by
  classical
  have eq (j : ℕ) :
      weighted a v (k + 1) ^ (j + 1) = weighted a (v ^ (j + 1)) ((j + 1) * k + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ _ (j + 1), ih, product, pow_succ v (j + 1)]; congr 1
      simp [cutoff, Nat.succ_mul]; omega
  have par := parameters a (v ^ (t + 1)) ha (fun i ↦ pow_ne_zero _ (hv i)) ((t + 1) * k + 1)
  dsimp only; rw [eq]; exact ⟨rfl, par.1, par.2.1⟩

end Cslib.CodingTheory.ReedSolomon.Products
