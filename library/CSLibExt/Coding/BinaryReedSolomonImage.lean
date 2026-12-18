/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Binary coordinate images of full-length Reed–Solomon codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.1, p. 195; §2.7, Exercise 2.18(1)–(2), pp. 47–48; the exercises ask for
binary images and a relative-distance bound for binary RS codes. Here basis expansion gives
exact finite dimensions and a distance lower bound, with rounding when the target rate is not
attainable exactly. -/

namespace Cslib.CodingTheory.BinaryReedSolomon

open Module Finset
local notation "B" => ZMod 2

variable {t N : ℕ}

private abbrev pos (N t : ℕ) : Fin N × Fin t ≃ Fin (t * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N t))

/-- **Flattened binary expansion.** For any alphabet $A$, encode its symbols as $t$ bits
using a map $e$. Concatenate the blocks of a length-$N$ word, in symbol-major order, to get
one word indexed by the $tN$ bit positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(1)–(2), pp. 47–48; The exercise asks for binary codes from alphabets of size
2^t. Here flattening is defined for any symbol-to-bit-block map; the definition alone does not
guarantee distance preservation. -/
@[expose] public def expandWord {A : Type*} (e : A → Fin t → B) (u : Fin N → A)
    (x : Fin (t * N)) : B :=
  let ij := (finProdFinEquiv.trans (finCongr (Nat.mul_comm N t))).symm x
  e (u ij.1) ij.2

/-- **Bit distance as a sum of block distances.** For any alphabet, any map from symbols to
$t$ bits and any pair of length-$N$ words, their expanded Hamming distance is the sum over
the $N$ positions of the Hamming distances between the corresponding symbol encodings.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(1)–(2), pp. 47–48; The exercise asks that expansion not reduce minimum
distance. Here the bit distance for an arbitrary symbol map is expressed exactly as a sum of
within-block distances. -/
public theorem distance_sum {A : Type*} (e : A → Fin t → B) (u v : Fin N → A) :
    hammingDist (expandWord e u) (expandWord e v) = ∑ i, hammingDist (e (u i)) (e (v i)) := by
  simp only [hammingDist, card_filter]
  rw [← (pos N t).sum_comp (fun x ↦ if expandWord e u x ≠ expandWord e v x then (1 : ℕ) else 0),
    Fintype.sum_prod_type]
  simp only [expandWord, pos, Equiv.symm_apply_apply]

/-- **Distance bounds under injective expansion.** For an alphabet with decidable equality,
an injective symbol encoding into $t$ bits, and any two length-$N$ words at symbol distance
$d$, their flattened bit distance is between $d$ and $td$, inclusive.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(1)–(2), pp. 47–48; The exercise asks for a binary image with distance at
least the original distance. Here any injective t-bit symbol map sends a word pair at distance d
to a pair at distance between d and td. -/
public theorem expansion_distance {A : Type*} [DecidableEq A] (e : A → Fin t → B)
    (he : Function.Injective e) (u v : Fin N → A) :
    hammingDist u v ≤ hammingDist (expandWord e u) (expandWord e v) ∧
      hammingDist (expandWord e u) (expandWord e v) ≤ t * hammingDist u v := by
  rw [distance_sum, show hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 from card_filter ..,
    mul_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · by_cases h : u i = v i
    · simp [h]
    · rw [ite_eq_left h]; exact hammingDist_pos.mpr (he.ne h)
  · by_cases h : u i = v i
    · simp [h]
    · simpa only [h, ne_eq, not_false_eq_true, ite_true, mul_one, Fintype.card_fin] using
        (hammingDist_le_card_fintype (x := e (u i)) (y := e (v i)))

variable {K : Type*} [Field K] [Algebra B K]

private noncomputable def bitMap (b : Basis (Fin t) B K) : (Fin N → K) →ₗ[B] (Fin (t * N) → B) where
  toFun := expandWord b.equivFun
  map_add' u v := by funext x; simp [expandWord, map_add]
  map_smul' a u := by funext x; simp [expandWord, map_smul]

private lemma bitMap_inj (b : Basis (Fin t) B K) : Function.Injective (bitMap (N := N) b) := by
  intro u v h
  funext i
  apply b.equivFun.injective
  funext j
  have h' := congrFun h (pos N t (i,j))
  simpa only [bitMap, LinearMap.coe_mk, AddHom.coe_mk, expandWord, pos, Equiv.symm_apply_apply]
    using h'

/-- **Binary linear image of a symbol code.** Let $K$ be a field over $\mathbb F_2$ with a
binary basis $b$ of $t$ elements. For any $K$-linear code $C$ of length $N$, take the image
of its words under flattened basis expansion. This is a binary subspace of length $tN$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(2), pp. 47–48; the exercise asks to retain linearity under binary expansion.
Here the binary subspace is defined by expanding every codeword in a chosen basis of the
extension field. -/
public noncomputable def imageCode (b : Basis (Fin t) B K) (C : LinearCode K (Fin N)) :
    LinearCode B (Fin (t * N)) :=
  ((bitMap b).comp (C.subtype.restrictScalars B)).range

/-- **Membership in the binary image.** For a $K$-linear code $C$ of length $N$ over a
binary extension $K$ with a $t$-element binary basis $b$, the binary code consists exactly
of the flattened coordinate expansions of words of $C$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(2), pp. 47–48; the exercise asks for a binary linear code with expanded
parameters. Here membership is characterized by having an original codeword whose binary basis
coordinates flatten to the given word. -/
public theorem mem_image (b : Basis (Fin t) B K) (C : LinearCode K (Fin N)) (v : Fin (t * N) → B) :
    v ∈ imageCode b C ↔ ∃ u ∈ C, expandWord b.equivFun u = v := by
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

/-- **Rank and distance after restriction of scalars.** For a field $K$ with decidable
equality and any $t$-element binary basis, a length-$N$ linear code of dimension $k$ over $K$
has binary image dimension $tk$. Its minimum bit distance is at least its minimum symbol
distance, with infinity for a code containing no distinct pair of words.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.18(2), pp. 47–48; the exercise asks to multiply length and dimension by the
binary extension degree without losing distance. Here restriction of scalars gives dimension tk
and a lower, not generally equal, minimum bit distance; the zero code has infinite minimum
distance. -/
public theorem image_parameters [DecidableEq K] (b : Basis (Fin t) B K) (C : LinearCode K (Fin N)) :
    finrank B (imageCode b C) = t * finrank K C ∧ C.minDist ≤ (imageCode b C).minDist := by
  have hb : finrank B K = t := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  constructor
  · have h : Function.Injective ((bitMap b).comp (C.subtype.restrictScalars B)) := by
      intro u v he; exact Subtype.ext (bitMap_inj b he)
    rw [imageCode, LinearMap.finrank_range_of_inj h,
      ← Module.finrank_mul_finrank B K C, hb]
  · apply LinearCode.le_minDist_iff.mpr
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hn
    have hne : u.val ≠ v.val := fun h ↦ hn (congrArg (bitMap b) h)
    exact (C.minDist_le u.property v.property hne).trans (ENat.natCast_le_natCast.mpr
      (expansion_distance b.equivFun b.equivFun.injective u.val v.val).1)

private lemma log_bound {t Q d : ℕ} (ht : 0 < t) (hQ : Q = 2 ^ t) (R : ℝ) (hR : R ≤ 1)
    (hd : 1 - R ≤ (d : ℝ) / Q) : (1 - R) / Real.logb 2 (t * Q) ≤ (d : ℝ) / (t * Q) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hQ' : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hlog : (t : ℝ) ≤ Real.logb 2 (t * Q) := by
    rw [Real.logb_mul ht'.ne' hQ'.ne', hQ, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ht1]
  calc
    _ ≤ (1 - R) / t := div_le_div_of_nonneg_left (sub_nonneg.mpr hR) ht' hlog
    _ ≤ _ := by rw [mul_comm (t : ℝ), ← div_div]; exact div_le_div_of_nonneg_right hd ht'.le

/-- **Full-length binary Reed–Solomon parameters.** Let $t≥1$, $Q=2^t$, and let $α$ enumerate
all elements of a field $K$ of size $Q$ over $\mathbb F_2$. Choose any
binary basis of length $t$ and any $0≤k≤Q$. Expanding the full Reed–Solomon code of polynomials
of degree below $k$ gives a binary code of length $tQ$, dimension $tk$ and rate $R=k/Q$.
Its minimum distance is at least $Q-k+1$, and every distinct pair has relative bit distance at
least $(1-R)/\log_2(tQ)$. The subtraction is nonnegative since $k≤Q$; the zero code has
infinite minimum distance, not finite distance $Q+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.1, p. 195; §2.7, Exercise 2.18(2), pp. 47–48; the exercises ask for
parameters of binary expansions and the binary RS relative-distance bound. Here full length
Q=2^t and integral symbol dimension k give length tQ, binary dimension tk, rate k/Q and bit
distance at least Q−k+1 for any basis. -/
public theorem full_length (ht : 0 < t) (b : Basis (Fin t) B K)
    (α : Fin (2 ^ t) ≃ K) {k : ℕ} (hk : k ≤ 2 ^ t) :
    let Q : ℕ := 2 ^ t
    let C := imageCode b (ReedSolomon.code α k)
    let R := (k : ℝ) / Q
    finrank B C = t * k ∧ (finrank B C : ℝ) / (t * Q) = R ∧
      ((Q - k + 1 : ℕ) : ℕ∞) ≤ C.minDist ∧ (k = 0 → C.minDist = ⊤) ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (1 - R) / Real.logb 2 (t * Q) ≤
        (hammingDist u v : ℝ) / (t * Q) := by
  classical
  intro Q C R
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hp := image_parameters b (ReedSolomon.code α k)
  have hdim : finrank B C = t * k := hp.1.trans (by rw [ReedSolomon.finrank_code α.injective hk])
  have hdist : ((Q - k + 1 : ℕ) : ℕ∞) ≤ C.minDist :=
    (ReedSolomon.le_minDist_code α.injective).trans hp.2
  have hQ : 0 < Q := Nat.two_pow_pos _
  refine ⟨hdim, ?_, hdist, ?_, ?_⟩
  · rw [hdim, Nat.cast_mul]; dsimp [R]; field_simp
  · intro hz
    have h0 : C = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hdim, hz, mul_zero])
    apply top_unique (LinearCode.le_minDist_iff.mpr ?_)
    simp [h0]
  · intro u hu v hv huv
    apply log_bound ht rfl R ((div_le_one (by positivity : (0 : ℝ) < Q)).mpr (by exact_mod_cast hk))
    have h := ENat.natCast_le_natCast.mp (hdist.trans (C.minDist_le hu hv huv))
    have hh : Q ≤ hammingDist u v + k := by omega
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < Q)).mpr
    dsimp [R]; rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [show (Q : ℝ) ≤ hammingDist u v + (k : ℝ) by exact_mod_cast hh]

/-- **Relative minimum bit distance at positive symbol dimension.** Take $t≥1$, a binary
basis of size $t$ of an extension field $K$, a full enumeration of its $Q=2^t$ elements and
$1≤k≤Q$. The image of the degree-below-$k$ Reed–Solomon code has finite minimum distance $d$,
and $d/(tQ)≥(1-k/Q)/\log_2(tQ)$. The positivity of $k$ excludes the zero code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.1, p. 195; the exercise asks for a binary RS distance guarantee at a
prescribed rate. Here 1≤k≤Q gives finite minimum distance and relative bit distance at least
(1−k/Q)/log₂(tQ) for Q=2^t. -/
public theorem relative_minDist (ht : 0 < t) (b : Basis (Fin t) B K) (α : Fin (2 ^ t) ≃ K)
    {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 2 ^ t) :
    let Q : ℕ := 2 ^ t
    let C := imageCode b (ReedSolomon.code α k)
    C.minDist ≠ ⊤ ∧ (1 - (k : ℝ) / Q) / Real.logb 2 (t * Q) ≤ (C.minDist.toNat : ℝ) / (t * Q) := by
  intro Q C
  have h := full_length ht b α hk
  have hne : C ≠ ⊥ := fun hC ↦
    (Nat.mul_pos ht hk₀).ne' (h.1.symm.trans (Submodule.finrank_eq_zero.mpr hC))
  have hf := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (LinearCode.minDist_le_of_ne_bot hne)
  refine ⟨hf, ?_⟩
  have hQ : (0 : ℝ) < Q := by dsimp [Q]; positivity
  have hd : Q - k + 1 ≤ C.minDist.toNat := ENat.toNat_le_toNat h.2.2.1 hf
  apply log_bound ht rfl _ ((div_le_one hQ).mpr (by exact_mod_cast hk))
  have hh : Q ≤ C.minDist.toNat + k := by omega
  apply (le_div_iff₀ hQ).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hQ.ne']
  linarith [show (Q : ℝ) ≤ C.minDist.toNat + (k : ℝ) by exact_mod_cast hh]

/-- **Rounding an arbitrary target rate.** For $t≥1$ and real $0≤R≤1$, take the field of
$Q=2^t$ elements and let $k=\lceil RQ\rceil$. There is a binary basis and full field
enumeration producing a binary Reed–Solomon image of length $tQ$ with actual rate $k/Q$
in $[R,R+1/Q)$. Distinct binary words disagree on a fraction bounded below by
$(1-R)/\log_2(tQ)$, where $R$ here is the requested rate, not the rounded rate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.1, p. 195; the exercise phrases the target as rate R. Here k=⌈RQ⌉ gives
actual rate k/Q in [R,R+1/Q), with the relative-distance bound still expressed using the target
R. -/
public theorem exists_rounded (t : ℕ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) (hR' : R ≤ 1) :
    let Q : ℕ := 2 ^ t
    let K := GaloisField 2 t
    let k := ⌈R * Q⌉₊
    ∃ (b : Basis (Fin t) B K) (α : Fin Q ≃ K),
      let C := imageCode b (ReedSolomon.code α k)
      let rate := (finrank B C : ℝ) / (t * Q)
      rate = (k : ℝ) / Q ∧ R ≤ rate ∧ rate < R + 1 / Q ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (1 - R) / Real.logb 2 (t * Q) ≤
        (hammingDist u v : ℝ) / (t * Q) := by
  classical
  intro Q K k
  let b := (Module.finBasis B K).reindex (finCongr (GaloisField.finrank 2 ht.ne'))
  let α := ((Finite.equivFin K).trans (finCongr (GaloisField.card 2 t ht.ne'))).symm
  have hQ : (0 : ℝ) < Q := by dsimp [Q]; positivity
  have hRQ := mul_nonneg hR hQ.le
  have hk : k ≤ Q := Nat.ceil_le.mpr (by nlinarith)
  have hlow : R * Q ≤ (k : ℝ) := Nat.le_ceil _
  have hup : (k : ℝ) < R * Q + 1 := Nat.ceil_lt_add_one hRQ
  have h := full_length ht b α hk
  refine ⟨b, α, h.2.1, h.2.1 ▸ (le_div_iff₀ hQ).mpr hlow, ?_, ?_⟩
  · rw [h.2.1]; apply (div_lt_iff₀ hQ).mpr
    rw [add_mul, one_div, inv_mul_cancel₀ hQ.ne']; exact hup
  · intro u hu v hv huv
    have hd := ENat.natCast_le_natCast.mp (h.2.2.1.trans (LinearCode.minDist_le hu hv huv))
    have hd' : (Q : ℝ) - k + 1 ≤ hammingDist u v := by exact_mod_cast hd
    apply log_bound ht rfl R hR'
    apply (le_div_iff₀ hQ).mpr
    nlinarith

end Cslib.CodingTheory.BinaryReedSolomon
