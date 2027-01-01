/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.HigherOrderMDS
public import CSLibExt.Coding.ListDecodingMDS
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Algebra.Field.ZMod

/-!
# Ordinary and average-radius list decoding at the Singleton radius

The Hamming-ball radius is absolute: integer division takes the floor of $L(n-k)/(L+1)$.
The average-radius condition, in contrast, compares the sum of distances before any rounding.
The source attributions below follow the roadmap; the proofs and ternary example are derived here.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open MathlibExt.Combinatorics.Coding.ListDecoding

/-- **Ordinary list decoding at the generalized Singleton radius.** For a linear $[n,k]$ code
over a finite field satisfying the average-radius condition of order $L$, each closed Hamming
ball of radius $\lfloor L(n-k)/(L+1)\rfloor$ contains at most $L$ codewords. For $n>0$ this
is the relative radius $\frac{L}{L+1}\frac{n-k}{n}$. This formulation is derived here.

Source: [J. Brakensiek, S. Gopi and V. Makam, *Generic Reed–Solomon Codes Achieve List-Decoding
Capacity* (Definitions 1.2 and 1.9)][brakensiekGopiMakam2024generic] (not read; unverified).

Source: [C. Shangguan and I. Tamo, *Combinatorial List-Decoding of Reed–Solomon Codes Beyond
the Johnson Radius* (Theorem 1.2)][shangguanTamo2020combinatorial] (not read; unverified). -/
theorem IsListDecodingMDS.isListDecodable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n L : ℕ} {C : LinearCode F (Fin n)} [DecidablePred (· ∈ C)] (h : C.IsListDecodingMDS L) :
    IsListDecodable (Finset.univ.filter (· ∈ C)) (L * (n - Module.finrank F C) / (L + 1)) L := by
  intro y
  let e := L * (n - Module.finrank F C) / (L + 1)
  let B := (Finset.univ.filter (· ∈ C)).filter fun w ↦ hammingDist y w ≤ e
  change B.card ≤ L
  by_contra! hcard
  obtain ⟨f⟩ : Nonempty (Fin (L + 1) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let g : B ↪ C :=
    ⟨fun w ↦ ⟨w.val, (Finset.mem_filter.mp (Finset.mem_filter.mp w.property).1).2⟩,
      fun _ _ hab ↦ Subtype.ext (congrArg (fun v : C ↦ v.val) hab)⟩
  obtain ⟨j, hj⟩ := exists_outside_ball_of_isListDecodingMDS h y (f.trans g)
  have hin := (Finset.mem_filter.mp (f j).property).2
  rw [hammingDist_comm] at hin
  exact hj.not_ge ((Nat.mul_comm ..) ▸ (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mp hin)

/-- **Order one is the classical minimum-distance condition.** A linear $[n,k]$ code satisfies
list-decoding MDS of order one if and only if its minimum distance is at least $n-k+1$.
The zero code is included, with minimum distance $\infty$.

Source: [J. Brakensiek, S. Gopi and V. Makam, *Generic Reed–Solomon Codes Achieve List-Decoding
Capacity* (Definitions 1.2 and 1.9)][brakensiekGopiMakam2024generic] (not read; unverified).
The equivalence is derived here from the triangle inequality. -/
theorem isListDecodingMDS_one_iff_le_minDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} :
    C.IsListDecodingMDS 1 ↔ ((n - Module.finrank F C + 1 : ℕ) : ℕ∞) ≤ C.minDist := by
  rw [le_minDist_iff]
  constructor
  · intro h a ha b hb hab
    let p : Fin 2 ↪ C := ⟨![⟨a, ha⟩, ⟨b, hb⟩], Matrix.injective_pair_iff_ne.mpr
      (fun he ↦ hab (congrArg (fun w : C ↦ w.val) he))⟩
    have hd : n - Module.finrank F C < hammingDist a b := by
      simpa [p, Fin.sum_univ_two] using h b p
    exact_mod_cast hd
  · intro h y p
    have hne : (p 0).val ≠ (p 1).val := fun he ↦ Fin.zero_ne_one (p.injective (Subtype.ext he))
    have hd : n - Module.finrank F C + 1 ≤ hammingDist (p 0).val (p 1).val := by
      exact_mod_cast h _ (p 0).property _ (p 1).property hne
    simpa [Fin.sum_univ_two] using hd.trans (hammingDist_triangle_right (p 0).val (p 1).val y)

/-- **Order one is equivalent to MDS.** A linear $[n,k]$ code satisfies the average-radius
condition of order one precisely when deleting any $n-k$ coordinates still distinguishes all its
codewords. This also holds for the zero code.

Source: [R. M. Roth, *Higher-Order MDS Codes* (higher-order MDS notion)][roth2022higherOrderMDS]
(not read; unverified). The equivalence with erasure correction is derived here. -/
theorem isListDecodingMDS_one_iff_isMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} : C.IsListDecodingMDS 1 ↔ HigherOrderMDS.IsMDS C := by
  rw [isListDecodingMDS_one_iff_le_minDist, le_minDist_iff]
  constructor
  · intro h S hS a ha b hb hagree
    by_contra hne
    have hd : n - Module.finrank F C + 1 ≤ hammingDist a b := by exact_mod_cast h a ha b hb hne
    have hle : hammingDist a b ≤ S.card := Finset.card_le_card fun i hi ↦
      by_contra fun hiS ↦ (Finset.mem_filter.mp hi).2 (hagree i hiS)
    omega
  · intro h a ha b hb hne
    suffices hd : n - Module.finrank F C < hammingDist a b by exact_mod_cast hd
    by_contra! hle
    let D := Finset.univ.filter fun i ↦ a i ≠ b i
    obtain ⟨S, hDS, -, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ D)
      (show D.card ≤ n - Module.finrank F C from hle) (by simp)
    exact hne (h S hcard a ha b hb fun i hi ↦ of_not_not fun hab ↦ hi (hDS (by simp [D, hab])))

private def repeatTwo : ZMod 3 →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
  LinearMap.pi ![LinearMap.id, LinearMap.id, 0]

private theorem mem_repeatTwo_range {w : Fin 3 → ZMod 3} :
    w ∈ LinearMap.range repeatTwo ↔ w 0 = w 1 ∧ w 2 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h01, h2⟩
    refine ⟨w 0, funext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact h01
    · exact h2.symm

private theorem repeatTwo_listDecodable :
    IsListDecodable (Set.toFinite (LinearMap.range repeatTwo : Set (Fin 3 → ZMod 3))).toFinset
      1 2 := by
  let W := Finset.univ.filter fun w : Fin 3 → ZMod 3 ↦ w 0 = w 1 ∧ w 2 = 0
  have hW : (Set.toFinite (LinearMap.range repeatTwo : Set (Fin 3 → ZMod 3))).toFinset = W := by
    ext w
    simpa [W] using mem_repeatTwo_range (w := w)
  rw [hW]
  unfold IsListDecodable
  decide

/-- **Ordinary list decoding need not control average radius.** The ternary code
$C=\{(a,a,0):a\in\mathbb F_3\}$ has length three and dimension one. For $L=2$ its Singleton
radius is $4/3$: each closed ball contains at most two codewords. But the three distances from
zero sum to $0+2+2=4$, exactly $L(n-k)$, violating the strict average-radius inequality.

Source: [J. Brakensiek, S. Gopi and V. Makam, *Generic Reed–Solomon Codes Achieve List-Decoding
Capacity* (Definitions 1.2 and 1.9)][brakensiekGopiMakam2024generic] (not read; unverified).
The example is derived here. -/
theorem exists_listDecodable_not_isListDecodingMDS :
    ∃ C : LinearCode (ZMod 3) (Fin 3), (∀ w, w ∈ C ↔ w 0 = w 1 ∧ w 2 = 0) ∧
      Module.finrank (ZMod 3) C = 1 ∧
      IsListDecodable (Set.toFinite (C : Set (Fin 3 → ZMod 3))).toFinset
        (2 * (3 - Module.finrank (ZMod 3) C) / 3) 2 ∧ ¬ C.IsListDecodingMDS 2 := by
  let C := LinearMap.range repeatTwo
  have hinj : Function.Injective repeatTwo := fun _ _ he ↦ congrFun he 0
  have hk : Module.finrank (ZMod 3) C = 1 := by
    exact (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_self (ZMod 3))
  refine ⟨C, fun _ ↦ mem_repeatTwo_range, hk, ?_, ?_⟩
  · rw [hk]
    exact repeatTwo_listDecodable
  · let p : Fin 3 ↪ C := ⟨fun i ↦ ⟨repeatTwo i, LinearMap.mem_range_self _ _⟩,
        fun _ _ he ↦ hinj (congrArg (fun w : C ↦ w.val) he)⟩
    intro h
    have hd := h 0 p
    rw [hk] at hd
    exact (by decide : ¬ 2 * (3 - 1) < ∑ i : Fin 3, hammingDist (repeatTwo i) 0) hd

end Cslib.CodingTheory.LinearCode
