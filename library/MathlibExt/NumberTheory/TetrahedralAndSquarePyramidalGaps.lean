/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Least gaps between tetrahedral and square pyramidal numbers

Tetrahedral numbers $T_m$ and square pyramidal numbers $S_n$, the signed gaps $T_m-S_n$, and
a kernel-checked list of the pairs with small gaps for $1\le n\le8192$ and $m\ge1$.
-/

namespace MetaMathlibExt
namespace FriendlyPyramids
/-- **Tetrahedral numbers.** `tetra m` is $m(m+1)(m+2)/6$ in $\mathbb Z$, the $m$-th
tetrahedral number. -/
public def tetra (m : ℕ) : ℤ := (m:ℤ)*(m+1)*(m+2)/6
/-- **Square pyramidal numbers.** `pyramid n` is $n(n+1)(2n+1)/6$ in $\mathbb Z$, the $n$-th
square pyramidal number. -/
public def pyramid (n : ℕ) : ℤ := (n:ℤ)*(n+1)*(2*n+1)/6
/-- **Signed gap.** `gap n m` is $T_m-S_n$, the $m$-th tetrahedral number minus the $n$-th
square pyramidal number. -/
public def gap (n m : ℕ) := tetra m-pyramid n
/-- **The near pairs.** Eleven triples $(n,m,g)$, each a pair with its signed gap $g$; the main
theorem shows that for $1\le n\le8192$ and $m\ge1$ these are exactly the pairs with
$|g|\le6$. -/
public def near : List (ℕ × ℕ × ℤ) := [(1,1,0),(1,2,3),(2,1,-4),(2,2,-1),(2,3,5),
  (3,3,-4),(3,4,6),(4,5,5),(5,6,1),(9,11,1),(13,16,-3)]
/-- **Closest pair of a range.** For $n\le16$, $17\le n\le128$, $129\le n\le1024$ and
$n\ge1025$, the triple $(1,1,0)$, $(36,45,9)$, $(163,205,41)$ or $(2406,3031,-335)$: a pair
$(n',m')$ and its signed gap. The main theorem shows that it is the unique closest pair for the
range containing $n$, when $1\le n\le8192$. -/
public def best (n : ℕ) : ℕ × ℕ × ℤ := if n≤16 then (1,1,0) else if n≤128 then (36,45,9)
  else if n≤1024 then (163,205,41) else (2406,3031,-335)
private lemma inc : StrictMono tetra := by
  apply strictMono_nat_of_lt_succ; intro m
  have h : 6 ≤ ((m:ℤ)+1)*((m:ℤ)+2)*((m:ℤ)+3)-(m:ℤ)*(m+1)*(m+2) := by
    nlinarith [sq_nonneg (m:ℤ),show (0:ℤ)≤m by positivity]
  unfold tetra; push_cast; rw [show (m:ℤ)+1+1=m+2 by ring,show (m:ℤ)+1+2=m+3 by ring]; omega
private def low (n : ℕ) := if n≤16 then 63*n/50-3 else (1259921*(2*n+1)+1000000)/2000000-1
private def high (n : ℕ) := low n+(if n≤16 then 10 else 0)
private def valid (n m : ℕ) := (|gap n m|≤6 ↔ (n,m,gap n m)∈near) ∧
    |(best n).2.2|≤|gap n m| ∧ (|gap n m|=|(best n).2.2| ↔ n=(best n).1 ∧ m=(best n).2.1)
private instance validDec (n m : ℕ) : Decidable (valid n m) := by unfold valid; infer_instance
private def window (n : ℕ) : Prop :=
  let cut:=max 6 |(best n).2.2|
  (0<low n → gap n (low n-1)< -cut) ∧ cut<gap n (high n+1) ∧
  (∀ j : Fin (high n-low n+1), 0<low n+j.val → valid n (low n+j.val))
private instance windowDec (n : ℕ) : Decidable (window n) := by unfold window; infer_instance
private lemma group0 : ∀ j : Fin 256, window (1+j.val) := by decide +kernel
private lemma group256 : ∀ j : Fin 256, window (257+j.val) := by decide +kernel
private lemma group512 : ∀ j : Fin 256, window (513+j.val) := by decide +kernel
private lemma group768 : ∀ j : Fin 256, window (769+j.val) := by decide +kernel
private lemma group1024 : ∀ j : Fin 256, window (1025+j.val) := by decide +kernel
private lemma group1280 : ∀ j : Fin 256, window (1281+j.val) := by decide +kernel
private lemma group1536 : ∀ j : Fin 256, window (1537+j.val) := by decide +kernel
private lemma group1792 : ∀ j : Fin 256, window (1793+j.val) := by decide +kernel
private lemma group2048 : ∀ j : Fin 256, window (2049+j.val) := by decide +kernel
private lemma group2304 : ∀ j : Fin 256, window (2305+j.val) := by decide +kernel
private lemma group2560 : ∀ j : Fin 256, window (2561+j.val) := by decide +kernel
private lemma group2816 : ∀ j : Fin 256, window (2817+j.val) := by decide +kernel
private lemma group3072 : ∀ j : Fin 256, window (3073+j.val) := by decide +kernel
private lemma group3328 : ∀ j : Fin 256, window (3329+j.val) := by decide +kernel
private lemma group3584 : ∀ j : Fin 256, window (3585+j.val) := by decide +kernel
private lemma group3840 : ∀ j : Fin 256, window (3841+j.val) := by decide +kernel
private lemma group4096 : ∀ j : Fin 256, window (4097+j.val) := by decide +kernel
private lemma group4352 : ∀ j : Fin 256, window (4353+j.val) := by decide +kernel
private lemma group4608 : ∀ j : Fin 256, window (4609+j.val) := by decide +kernel
private lemma group4864 : ∀ j : Fin 256, window (4865+j.val) := by decide +kernel
private lemma group5120 : ∀ j : Fin 256, window (5121+j.val) := by decide +kernel
private lemma group5376 : ∀ j : Fin 256, window (5377+j.val) := by decide +kernel
private lemma group5632 : ∀ j : Fin 256, window (5633+j.val) := by decide +kernel
private lemma group5888 : ∀ j : Fin 256, window (5889+j.val) := by decide +kernel
private lemma group6144 : ∀ j : Fin 256, window (6145+j.val) := by decide +kernel
private lemma group6400 : ∀ j : Fin 256, window (6401+j.val) := by decide +kernel
private lemma group6656 : ∀ j : Fin 256, window (6657+j.val) := by decide +kernel
private lemma group6912 : ∀ j : Fin 256, window (6913+j.val) := by decide +kernel
private lemma group7168 : ∀ j : Fin 256, window (7169+j.val) := by decide +kernel
private lemma group7424 : ∀ j : Fin 256, window (7425+j.val) := by decide +kernel
private lemma group7680 : ∀ j : Fin 256, window (7681+j.val) := by decide +kernel
private lemma group7936 : ∀ j : Fin 256, window (7937+j.val) := by decide +kernel
private lemma test (n : ℕ) (h : 0 < n) (hh : n ≤ 8192) : window n := by
  by_cases h0:n≤256
  · let t : Fin 256 := ⟨n-1,by omega⟩
    have z : 1+t.val=n := by dsimp [t]; omega
    exact z ▸ group0 t
  by_cases h256:n≤512
  · let t : Fin 256 := ⟨n-257,by omega⟩
    have z : 257+t.val=n := by dsimp [t]; omega
    exact z ▸ group256 t
  by_cases h512:n≤768
  · let t : Fin 256 := ⟨n-513,by omega⟩
    have z : 513+t.val=n := by dsimp [t]; omega
    exact z ▸ group512 t
  by_cases h768:n≤1024
  · let t : Fin 256 := ⟨n-769,by omega⟩
    have z : 769+t.val=n := by dsimp [t]; omega
    exact z ▸ group768 t
  by_cases h1024:n≤1280
  · let t : Fin 256 := ⟨n-1025,by omega⟩
    have z : 1025+t.val=n := by dsimp [t]; omega
    exact z ▸ group1024 t
  by_cases h1280:n≤1536
  · let t : Fin 256 := ⟨n-1281,by omega⟩
    have z : 1281+t.val=n := by dsimp [t]; omega
    exact z ▸ group1280 t
  by_cases h1536:n≤1792
  · let t : Fin 256 := ⟨n-1537,by omega⟩
    have z : 1537+t.val=n := by dsimp [t]; omega
    exact z ▸ group1536 t
  by_cases h1792:n≤2048
  · let t : Fin 256 := ⟨n-1793,by omega⟩
    have z : 1793+t.val=n := by dsimp [t]; omega
    exact z ▸ group1792 t
  by_cases h2048:n≤2304
  · let t : Fin 256 := ⟨n-2049,by omega⟩
    have z : 2049+t.val=n := by dsimp [t]; omega
    exact z ▸ group2048 t
  by_cases h2304:n≤2560
  · let t : Fin 256 := ⟨n-2305,by omega⟩
    have z : 2305+t.val=n := by dsimp [t]; omega
    exact z ▸ group2304 t
  by_cases h2560:n≤2816
  · let t : Fin 256 := ⟨n-2561,by omega⟩
    have z : 2561+t.val=n := by dsimp [t]; omega
    exact z ▸ group2560 t
  by_cases h2816:n≤3072
  · let t : Fin 256 := ⟨n-2817,by omega⟩
    have z : 2817+t.val=n := by dsimp [t]; omega
    exact z ▸ group2816 t
  by_cases h3072:n≤3328
  · let t : Fin 256 := ⟨n-3073,by omega⟩
    have z : 3073+t.val=n := by dsimp [t]; omega
    exact z ▸ group3072 t
  by_cases h3328:n≤3584
  · let t : Fin 256 := ⟨n-3329,by omega⟩
    have z : 3329+t.val=n := by dsimp [t]; omega
    exact z ▸ group3328 t
  by_cases h3584:n≤3840
  · let t : Fin 256 := ⟨n-3585,by omega⟩
    have z : 3585+t.val=n := by dsimp [t]; omega
    exact z ▸ group3584 t
  by_cases h3840:n≤4096
  · let t : Fin 256 := ⟨n-3841,by omega⟩
    have z : 3841+t.val=n := by dsimp [t]; omega
    exact z ▸ group3840 t
  by_cases h4096:n≤4352
  · let t : Fin 256 := ⟨n-4097,by omega⟩
    have z : 4097+t.val=n := by dsimp [t]; omega
    exact z ▸ group4096 t
  by_cases h4352:n≤4608
  · let t : Fin 256 := ⟨n-4353,by omega⟩
    have z : 4353+t.val=n := by dsimp [t]; omega
    exact z ▸ group4352 t
  by_cases h4608:n≤4864
  · let t : Fin 256 := ⟨n-4609,by omega⟩
    have z : 4609+t.val=n := by dsimp [t]; omega
    exact z ▸ group4608 t
  by_cases h4864:n≤5120
  · let t : Fin 256 := ⟨n-4865,by omega⟩
    have z : 4865+t.val=n := by dsimp [t]; omega
    exact z ▸ group4864 t
  by_cases h5120:n≤5376
  · let t : Fin 256 := ⟨n-5121,by omega⟩
    have z : 5121+t.val=n := by dsimp [t]; omega
    exact z ▸ group5120 t
  by_cases h5376:n≤5632
  · let t : Fin 256 := ⟨n-5377,by omega⟩
    have z : 5377+t.val=n := by dsimp [t]; omega
    exact z ▸ group5376 t
  by_cases h5632:n≤5888
  · let t : Fin 256 := ⟨n-5633,by omega⟩
    have z : 5633+t.val=n := by dsimp [t]; omega
    exact z ▸ group5632 t
  by_cases h5888:n≤6144
  · let t : Fin 256 := ⟨n-5889,by omega⟩
    have z : 5889+t.val=n := by dsimp [t]; omega
    exact z ▸ group5888 t
  by_cases h6144:n≤6400
  · let t : Fin 256 := ⟨n-6145,by omega⟩
    have z : 6145+t.val=n := by dsimp [t]; omega
    exact z ▸ group6144 t
  by_cases h6400:n≤6656
  · let t : Fin 256 := ⟨n-6401,by omega⟩
    have z : 6401+t.val=n := by dsimp [t]; omega
    exact z ▸ group6400 t
  by_cases h6656:n≤6912
  · let t : Fin 256 := ⟨n-6657,by omega⟩
    have z : 6657+t.val=n := by dsimp [t]; omega
    exact z ▸ group6656 t
  by_cases h6912:n≤7168
  · let t : Fin 256 := ⟨n-6913,by omega⟩
    have z : 6913+t.val=n := by dsimp [t]; omega
    exact z ▸ group6912 t
  by_cases h7168:n≤7424
  · let t : Fin 256 := ⟨n-7169,by omega⟩
    have z : 7169+t.val=n := by dsimp [t]; omega
    exact z ▸ group7168 t
  by_cases h7424:n≤7680
  · let t : Fin 256 := ⟨n-7425,by omega⟩
    have z : 7425+t.val=n := by dsimp [t]; omega
    exact z ▸ group7424 t
  by_cases h7680:n≤7936
  · let t : Fin 256 := ⟨n-7681,by omega⟩
    have z : 7681+t.val=n := by dsimp [t]; omega
    exact z ▸ group7680 t
  let t : Fin 256 := ⟨n-7937,by omega⟩
  have z : 7937+t.val=n := by dsimp [t]; omega
  exact z ▸ group7936 t
private lemma onList (n m : ℕ) (v : (n, m, gap n m) ∈ near) : |gap n m| ≤ 6 := by
  have := (by decide +kernel : ∀ t∈near, |t.2.2|≤6) (n,m,gap n m) v
  exact this
private lemma attain (n : ℕ) : gap (best n).1 (best n).2.1=(best n).2.2 := by
  unfold best; split_ifs <;> decide +kernel
private lemma checked (n m : ℕ) (h : 0 < n) (hn : n ≤ 8192) (hm : 0 < m) : valid n m := by
  obtain ⟨bot,top,inRange⟩:=test n h hn
  by_cases between:low n≤m ∧ m≤high n
  · let j : Fin (high n-low n+1) := ⟨m-low n,by omega⟩
    have e : low n+j.val=m := by dsimp [j]; omega
    rw [←e] at hm ⊢; exact inRange j hm
  have big : max 6 |(best n).2.2| < |gap n m| := by
    rcases lt_or_ge m (low n) with lo|hi
    · have t:=inc.monotone (show m≤low n-1 by omega)
      have v:=bot (by omega); unfold gap at *; rw [abs_of_neg (by omega : tetra m-pyramid n<0)]
      omega
    · have t:=inc.monotone (show high n+1≤m by omega)
      unfold gap at *; rw [abs_of_nonneg (by omega : 0≤tetra m-pyramid n)]; omega
  have nnear : (n,m,gap n m)∉near := fun q => (by omega : ¬|gap n m|≤6) (onList _ _ q)
  have notBest : ¬(n=(best n).1 ∧ m=(best n).2.1) := by
    rintro ⟨u,v⟩; have e:=attain n
    have eq : gap n m=(best n).2.2 := by calc
      gap n m = gap (best n).1 (best n).2.1 := congrArg₂ gap u v
      _ = _ := e
    rw [eq] at big; omega
  exact ⟨iff_of_false (by omega) nnear,by omega,iff_of_false (by omega) notBest⟩
end FriendlyPyramids
open FriendlyPyramids

/-- **Least gaps between tetrahedral and square pyramidal numbers.**
Write $T_m=m(m+1)(m+2)/6$ and $S_n=n(n+1)(2n+1)/6$. For $1\le n\le8192$ and
all $m\ge1$ there are precisely eleven pairs with $|T_m-S_n|\le6$. By signed gap they
are $-4:(2,1),(3,3)$; $-3:(13,16)$; $-1:(2,2)$; $0:(1,1)$; $1:(5,6),(9,11)$;
$3:(1,2)$; $5:(2,3),(4,5)$; and $6:(3,4)$, with $n$ first. In the ranges $1$–$16$,
$17$–$128$, $129$–$1024$ and $1025$–$8192$, the unique closest pairs are $(1,1)$,
$(36,45)$, $(163,205)$ and $(2406,3031)$ with signed gaps $0,9,41,-335$.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 50, exercise 50.7, p. 461](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=52). -/
public theorem least_gaps_between_tetrahedral_and_square_pyramidal_numbers :
    (∀ n m : ℕ, 0<n → n≤8192 → 0<m →
      (|gap n m|≤6 ↔ (n,m,gap n m)∈near) ∧ |(best n).2.2|≤|gap n m| ∧
      (|gap n m|=|(best n).2.2| ↔ n=(best n).1 ∧ m=(best n).2.1)) ∧
    (∀ n : ℕ, gap (best n).1 (best n).2.1=(best n).2.2) ∧
    near.Nodup ∧ near.length=11 ∧ ∀ t∈near, gap t.1 t.2.1=t.2.2 := by
  exact ⟨checked,attain,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
