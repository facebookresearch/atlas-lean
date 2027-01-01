/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Machine

/-!
# The stages of the seed-list machine

The parameters of the Nisan–Wigderson seed list, computed in unary from the input $x$ and the
table $t$, and the assembled raw computation `outU` of the seed list (`outU_eq`): with
$n = |x|$, the bit length $\lfloor \log_2 n \rfloor + 1$ (`bitLenU`), the table index length
$\lfloor \log_2 |t| \rfloor$ (`logU`), the seed length (`seedLenU`), a pad of length polynomial in
$n$ that bounds $2^a$ and $2^d$ (`padU`), the number of blocks kept (`capU`) and the accepted
masks (`masksU`).

## References

* [S. Vadhan, *Pseudorandomness* (§7.4.2, Construction 7.23)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.SeedList

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

set_option autoImplicit false

/-- **Bit length of a length.** A string of length $\lfloor \log_2 |x| \rfloor + 1$ (of length $1$
when $x$ is empty). -/
def bitLenU (x : List Bool) : List Bool := if x.isEmpty then [true] else logCount x

private theorem length_bitLenU (x : List Bool) : (bitLenU x).length = Nat.log 2 x.length + 1 := by
  unfold bitLenU
  cases x with
  | nil => simp
  | cons b x => simp [length_logCount, logLen]

private theorem polyBitLenU {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => bitLenU (f s) :=
  polyIte (polyEmpty hf) (polyConst [true]) (polyLogCount hf)

/-- **Binary logarithm of a length.** A string of length $\lfloor \log_2 |t| \rfloor$. -/
def logU (t : List Bool) : List Bool := (logCount t).tail

private theorem length_logU (t : List Bool) : (logU t).length = Nat.log 2 t.length := by
  unfold logU
  rw [List.length_tail, length_logCount, logLen]
  split_ifs with h
  · simp [h]
  · omega

private theorem polyLogU {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => logU (f s) :=
  (polyLogCount hf).comp polyTail

/-- **Seed length.** A string of length
$d = \min(\lfloor 10 \ell^2 / a \rfloor + 1, D(\lfloor \log_2 n \rfloor + 1))$, where $n = |x|$,
$\ell = \lfloor \log_2 |t| \rfloor$ and $a = \alpha(\lfloor \log_2 n \rfloor + 1)$. -/
def seedLenU (α D : ℕ) (x t : List Bool) : List Bool :=
  if α = 0 then (if D = 0 then [] else [true])
  else cntD (repU D (bitLenU x)) (repU α (bitLenU x)) (repU 10 (mulU (logU t) (logU t)))

private theorem length_seedLenU (α D : ℕ) (x t : List Bool) :
    (seedLenU α D x t).length =
      min (10 * (Nat.log 2 t.length) ^ 2 / (α * (Nat.log 2 x.length + 1)) + 1)
        (D * (Nat.log 2 x.length + 1)) := by
  unfold seedLenU
  split_ifs with hα hD
  · subst hα hD; simp
  · subst hα
    simp only [List.length_singleton, zero_mul, Nat.div_zero, zero_add]
    have : 1 ≤ D * (Nat.log 2 x.length + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · rw [length_cntD _ _ _ (by rw [length_repU, length_bitLenU]; positivity)]
    simp only [length_repU, length_bitLenU, length_mulU, length_logU]
    rw [Nat.min_comm, sq]

private theorem polySeedLenU (α D : ℕ) {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => seedLenU α D (f s) (g s) := by
  unfold seedLenU
  split_ifs
  · exact polyConst _
  · exact polyConst _
  · exact polyCntD (polyRepU D (polyBitLenU hf)) (polyRepU α (polyBitLenU hf))
      (polyRepU 10 (polyMulU (polyLogU hg) (polyLogU hg)))

/-- **Pad.** The string of $2 (2(|x| + 1))^{\alpha + D}$ zeros. -/
def padU (α D : ℕ) (x : List Bool) : List Bool :=
  List.replicate (2 * (2 * (x.length + 1)) ^ (α + D)) false

private theorem polyPadU (α D : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => padU α D (f s) := by
  have e : (fun x => padU α D x) = fun x => List.replicate
      ((Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.X + 1)) ^ (α + D) :
        Polynomial ℕ).eval x.length) false := by
    funext x
    simp [padU]
  have h : IsPolyTime fun x => padU α D x := by rw [e]; exact polySize _
  exact hf.comp h

/-- **Number of blocks kept.** A string of length $\min(p(n), \lfloor (2^a)^{1/10} \rfloor)$. -/
def capU (α D : ℕ) (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  capC (List.replicate (p.eval x.length) false) (pow2U (repU α (bitLenU x)) (padU α D x))

/-- **Accepted masks.** The record of the masks accepted by the greedy search. -/
def masksU (α D : ℕ) (x t : List Bool) : List Bool :=
  greedyL (pow2U (seedLenU α D x t) (padU α D x)) (zeros (seedLenU α D x t)) (logU t)
    (repU α (bitLenU x))

/-- **The seed list, raw.** The canonical encoding of the seed list, computed by the loops of the
seed-list machine. -/
def outU (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) : List Bool :=
  outL (pow2U (seedLenU α D x t) (padU α D x)) (zeros (seedLenU α D x t))
    (takeFrames (capU α D p x) (masksU α D x t)) t

/-- **The raw seed list is polynomial-time.** If $f$ and $g$ are polynomial-time, so is $s \mapsto$
`outU α D p (f s) (g s)`. -/
theorem polyOutU (α D : ℕ) (p : Polynomial ℕ) {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => outU α D p (f s) (g s) := by
  have hd := polySeedLenU α D hf hg
  have hP := polyPadU α D hf
  have hpn : IsPolyTime fun s => List.replicate (p.eval (f s).length) false :=
    hf.comp (polySize p)
  have hcap : IsPolyTime fun s => capU α D p (f s) :=
    polyCapC hpn (polyPow2U (polyRepU α (polyBitLenU hf)) hP)
  have hmasks : IsPolyTime fun s => masksU α D (f s) (g s) :=
    polyGreedyL (polyPow2U hd hP) (hd.comp polyZeros) (polyLogU hg) (polyRepU α (polyBitLenU hf))
  exact polyOutL (polyPow2U hd hP) (hd.comp polyZeros) (polyTakeFrames hcap hmasks) hg

private theorem two_pow_bitLen_le (n : ℕ) : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp h)
    rw [pow_succ]
    omega

private theorem two_pow_le_pad (k α D n : ℕ) (hk : k ≤ α + D) :
    2 * 2 ^ (k * (Nat.log 2 n + 1)) ≤ 2 * (2 * (n + 1)) ^ (α + D) := by
  have h₁ : 2 ^ (k * (Nat.log 2 n + 1)) ≤ (2 * (n + 1)) ^ k := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_bitLen_le n) k
  have h₂ : (2 * (n + 1)) ^ k ≤ (2 * (n + 1)) ^ (α + D) :=
    Nat.pow_le_pow_right (by omega) hk
  omega

/-- **The raw seed list is the seed list.** `outU α D p x t` is the canonical encoding of
`seedList α D p x t`. -/
theorem outU_eq (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) :
    outU α D p x t = bitEncode (seedList α D p x t) := by
  set L := Nat.log 2 x.length + 1 with hL
  set ℓ := Nat.log 2 t.length with hℓ
  set a := α * L with ha
  set d := min (10 * ℓ ^ 2 / a + 1) (D * L) with hd
  have hdl : (seedLenU α D x t).length = d := length_seedLenU α D x t
  have hz : zeros (seedLenU α D x t) = natBits d 0 := by
    rw [zeros_eq, hdl, natBits_zero]
  have hpad : (padU α D x).length = 2 * (2 * (x.length + 1)) ^ (α + D) := by simp [padU]
  have hW : (pow2U (seedLenU α D x t) (padU α D x)).length = 2 ^ d := by
    rw [length_pow2U _ _ (by
      rw [hdl, hpad]
      have h₁ : 2 ^ d ≤ 2 ^ (D * L) := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      have h₂ := two_pow_le_pad D α D x.length (by omega)
      rw [← hL] at h₂
      omega), hdl]
  have hA : (pow2U (repU α (bitLenU x)) (padU α D x)).length = 2 ^ a := by
    have hra : (repU α (bitLenU x)).length = a := by rw [length_repU, length_bitLenU]
    rw [length_pow2U _ _ (by
      rw [hra, hpad]
      exact two_pow_le_pad α α D x.length (by omega)), hra]
  have hcap : (capU α D p x).length = min (p.eval x.length) (Nat.nthRoot 10 (2 ^ a)) := by
    rw [capU, length_capC, hA, List.length_replicate]
  have hmasks : masksU α D x t = pk (accMasks d ℓ a) := by
    rw [masksU, hz, greedyL_eq, hW, length_logU, length_repU, length_bitLenU]
    rfl
  have hacc := (greedyDesign_eq d ℓ a).2
  rw [outU, hz, hmasks, takeFrames_eq, hcap, outL_eq, hW, seedList_eq]
  change _ = pk (List.map bitEncode _)
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  rw [Function.comp_apply, rowL_eq]
  intro m hm
  obtain ⟨k, rfl⟩ := hacc m (List.mem_of_mem_take hm)
  simp [length_natBits]

end Cslib.Complexity.NisanWigderson.SeedList
