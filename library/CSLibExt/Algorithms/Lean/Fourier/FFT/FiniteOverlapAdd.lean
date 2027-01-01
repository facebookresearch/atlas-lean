/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Fourier.FFT.SupportBoundedPadding

/-!
# Overlap-add block convolution with a finite FFT size

A finite signal of length `N` is cut into consecutive, disjoint blocks of
length `L ≥ 1` (there are `⌈N / L⌉` of them, and the last one is zero padded).
Each block is convolved with a kernel of length `M ≥ 1` by a length-`Q`
cyclic convolution, which is the inverse length-`Q` DFT of the product of the
two length-`Q` DFTs. Shifting every frame by its block start `b * L` and
adding the frames is the overlap-add method.

The main result, `overlapAdd_eq_linearConvolution`, states that for
`Q ≥ L + M - 1` overlap-add equals the full linear convolution of the signal
with the kernel at every natural index, including the final `M - 1` tail.
The proof splits into a transform-free reindexing of the convolution sum
(`linearConvolution_eq_sum_shifted_blocks`) and the zero-padding identity for
each frame (`blockFrame_eq_linearConvolution`, from `padded_cyclic_eq_linear`).

Three boundary results show the hypotheses matter:

- `truncation_to_input_length_fails`: for `N ≥ 1` and `M ≥ 2`, keeping only the
  first `N` output samples loses the tail for some signal and kernel;
- `overlapAdd_ne_linearConvolution_of_short_fft`: once the signal holds a full
  first block (`L ≤ N`), every FFT size `Q < L + M - 1` gives a wrong output.
  When `Q < L` or `Q < M` the cause is truncation, not wraparound: zero
  extension to length `Q` discards block or kernel entries;
- `overlapAdd_aliases_of_short_fft`: when also `L ≤ Q` and `M ≤ Q`, the
  failure is circular aliasing; the last linear coefficient, at index
  `L + M - 2`, wraps onto index `L + M - 2 - Q`.

The restrictions are needed: for `M = 1` the tail is empty, and a signal
shorter than one block can make a short FFT size harmless.

Reference: A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal
Processing*, linear convolution with the DFT by the overlap-add method.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Algorithms.Lean.Fourier.FFT.FiniteOverlapAdd

open CSLibExt.Algorithms.Lean.Fourier.FFT.SupportBoundedPadding

/-! ### Block partition -/

/-- Number of hop-`L` blocks covering a length-`N` signal: `⌈N / L⌉`. -/
def blockCount (N L : ℕ) : ℕ :=
  (N + L - 1) / L

/-- Block `b` of a length-`N` signal at hop `L`: samples `b * L` through
`b * L + L - 1`, zero past the end of the signal. -/
def block (N L : ℕ) (x : Fin N → ℂ) (b : ℕ) : Fin L → ℂ :=
  fun i => extendNat N x (b * L + i.val)

/-- For `L ≥ 1`, the blocks cover the signal: `N ≤ blockCount N L * L`. -/
theorem le_blockCount_mul (N L : ℕ) (hL : 1 ≤ L) :
    N ≤ blockCount N L * L := by
  unfold blockCount
  have hL0 : 0 < L := by omega
  have hmod : (N + L - 1) / L * L + (N + L - 1) % L = N + L - 1 := by
    have h := Nat.div_add_mod (N + L - 1) L
    rwa [mul_comm] at h
  have hlt : (N + L - 1) % L < L := Nat.mod_lt _ hL0
  set A := (N + L - 1) / L * L with hA
  set r := (N + L - 1) % L with hr
  omega

/-- No block is empty: for `N ≥ 1` and `L ≥ 1`, the last block starts inside the signal,
`(blockCount N L - 1) * L < N`. -/
theorem blockCount_sub_one_mul_lt (N L : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    (blockCount N L - 1) * L < N := by
  unfold blockCount
  have hL0 : 0 < L := by omega
  have hle : (N + L - 1) / L * L ≤ N + L - 1 := Nat.div_mul_le_self _ _
  have hq : 1 ≤ (N + L - 1) / L := (Nat.one_le_div_iff hL0).mpr (by omega)
  have hsub : ((N + L - 1) / L - 1) * L = (N + L - 1) / L * L - L := by
    rw [Nat.sub_mul, one_mul]
  set A := (N + L - 1) / L * L with hA
  set B := ((N + L - 1) / L - 1) * L with hB
  omega

/-- Inside the signal a block holds the signal sample. -/
theorem block_apply_of_lt (N L : ℕ) (x : Fin N → ℂ) (b : ℕ) (i : Fin L)
    (hi : b * L + i.val < N) :
    block N L x b i = x ⟨b * L + i.val, hi⟩ := by
  unfold block extendNat
  simp [hi]

/-- Past the end of the signal a block is zero padded. -/
theorem block_apply_eq_zero_of_le (N L : ℕ) (x : Fin N → ℂ) (b : ℕ) (i : Fin L)
    (hi : N ≤ b * L + i.val) :
    block N L x b i = 0 := by
  unfold block extendNat
  simp [Nat.not_lt.mpr hi]

/-- For `L ≥ 1`, sample `n` of the zero-extended signal is entry `n % L` of
block `n / L`. -/
theorem extendNat_eq_block_div_mod (N L : ℕ) (hL : 1 ≤ L) (x : Fin N → ℂ) (n : ℕ) :
    extendNat N x n = block N L x (n / L) ⟨n % L, Nat.mod_lt n (by omega)⟩ := by
  unfold block
  have h : (n / L) * L + n % L = n := by
    have hmod := Nat.div_add_mod n L
    rwa [mul_comm] at hmod
  rw [h]

/-! ### Block frames and overlap-add -/

/-- The length-`Q` cyclic convolution frame of block `b` with the kernel,
read at natural offsets and zero from offset `Q` on. -/
def blockFrame (Q : ℕ) [NeZero Q] (N L M : ℕ) (x : Fin N → ℂ) (h : Fin M → ℂ)
    (b : ℕ) : ℕ → ℂ :=
  fun t => if t < Q then
    cyclicConvolution Q (zeroExtend L Q (block N L x b)) (zeroExtend M Q h) (t : ZMod Q)
  else 0

/-- Overlap-add: shift each block frame by its block start `b * L` and add
the frames of all `blockCount N L` blocks. -/
def overlapAdd (Q : ℕ) [NeZero Q] (N L M : ℕ) (x : Fin N → ℂ) (h : Fin M → ℂ) :
    ℕ → ℂ :=
  fun n => ∑ b ∈ Finset.range (blockCount N L),
    if b * L ≤ n then blockFrame Q N L M x h b (n - b * L) else 0

/-- Each frame value inside the frame is the inverse length-`Q` DFT of the
product of the length-`Q` DFTs of the padded block and padded kernel. -/
theorem blockFrame_eq_invDFT_mul (Q : ℕ) [NeZero Q] (N L M : ℕ) (x : Fin N → ℂ)
    (h : Fin M → ℂ) (b t : ℕ) (ht : t < Q) :
    blockFrame Q N L M x h b t =
      ZMod.dft.symm (fun k => ZMod.dft (zeroExtend L Q (block N L x b)) k *
        ZMod.dft (zeroExtend M Q h) k) (t : ZMod Q) := by
  unfold blockFrame
  simp only [ht, ↓reduceIte]
  have hmul := cyclicConvolution_eq_invDFT_mul L M Q (block N L x b) h
  rw [hmul]

private theorem zeroExtend_eq_zero_of_le (M Q : ℕ) (x : Fin M → ℂ) (j : ZMod Q)
    (hj : M ≤ j.val) :
    zeroExtend M Q x j = 0 := by
  unfold zeroExtend
  exact extendNat_eq_zero_of_le M x j.val hj

private theorem linearConvolution_eq_zero_of_ge (L M : ℕ) (x : Fin L → ℂ) (h : Fin M → ℂ)
    (t : ℕ) (ht : L + M - 1 ≤ t) :
    linearConvolution L M x h t = 0 := by
  unfold linearConvolution
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hj
  have hjt : j ≤ t := by omega
  by_cases hjL : j < L
  · have htj : M ≤ t - j := by omega
    rw [extendNat_eq_zero_of_le M h (t - j) htj, mul_zero]
  · have hLj : L ≤ j := by omega
    rw [extendNat_eq_zero_of_le L x j hLj, zero_mul]

private theorem cyclic_eq_zero_of_ge (Q L M : ℕ) [NeZero Q] (x : Fin L → ℂ) (h : Fin M → ℂ)
    (t : ℕ) (htQ : t < Q) (ht : L + M - 1 ≤ t) :
    cyclicConvolution Q (zeroExtend L Q x) (zeroExtend M Q h) (t : ZMod Q) = 0 := by
  unfold cyclicConvolution
  refine Fintype.sum_eq_zero _ (fun j => ?_)
  by_cases hjL : j.val < L
  · have hval_t : (t : ZMod Q).val = t := ZMod.val_natCast_of_lt htQ
    have hadd : j + ((t : ZMod Q) - j) = (t : ZMod Q) := by abel
    have hval_add := congrArg ZMod.val hadd
    simp only [ZMod.val_add] at hval_add
    rw [hval_t] at hval_add
    have hmod_le := Nat.mod_le (j.val + ((t : ZMod Q) - j).val) Q
    have hle : t ≤ j.val + ((t : ZMod Q) - j).val := by omega
    have hMle : M ≤ ((t : ZMod Q) - j).val := by omega
    rw [zeroExtend_eq_zero_of_le M Q h _ hMle, mul_zero]
  · have hLle : L ≤ j.val := by omega
    rw [zeroExtend_eq_zero_of_le L Q x j hLle, zero_mul]

/-- With FFT size at least `L + M - 1`, every block frame is the full
linear convolution of that block with the kernel, at every natural
offset (the frame tail past `L + M - 1` is zero). -/
theorem blockFrame_eq_linearConvolution (Q : ℕ) [NeZero Q] (N L M : ℕ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hQ : L + M - 1 ≤ Q) (x : Fin N → ℂ) (h : Fin M → ℂ)
    (b : ℕ) :
    blockFrame Q N L M x h b = linearConvolution L M (block N L x b) h := by
  funext t
  by_cases htQ : t < Q
  · by_cases htLM : t < L + M - 1
    · unfold blockFrame
      simp only [htQ, ↓reduceIte]
      exact padded_cyclic_eq_linear L M Q hL hM hQ (block N L x b) h t htLM
    · have hge : L + M - 1 ≤ t := by omega
      have hframe0 : blockFrame Q N L M x h b t = 0 := by
        unfold blockFrame
        simp only [htQ, ↓reduceIte]
        exact cyclic_eq_zero_of_ge Q L M (block N L x b) h t htQ hge
      have hlin0 : linearConvolution L M (block N L x b) h t = 0 :=
        linearConvolution_eq_zero_of_ge L M (block N L x b) h t hge
      rw [hframe0, hlin0]
  · have hge : L + M - 1 ≤ t := by omega
    have hframe0 : blockFrame Q N L M x h b t = 0 := by
      unfold blockFrame
      simp [htQ]
    have hlin0 : linearConvolution L M (block N L x b) h t = 0 :=
      linearConvolution_eq_zero_of_ge L M (block N L x b) h t hge
    rw [hframe0, hlin0]

private theorem extendNat_block (N L : ℕ) (x : Fin N → ℂ) (b i : ℕ) :
    extendNat L (block N L x b) i =
      if i < L then extendNat N x (b * L + i) else 0 := by
  conv_lhs => unfold extendNat block
  by_cases hi : i < L
  · simp [hi]
  · simp [hi]

/-- For signals of lengths `N` and `M` and any `K ≥ N`, coefficient `n` of the
linear convolution is the sum over `j < K` of entry `j` of the first zero-extended
signal times entry `n - j` of the second, with the terms at `j > n` replaced by
zero. -/
private theorem linearConvolution_eq_sum_range {N K : ℕ} (hNK : N ≤ K) (M : ℕ)
    (x : Fin N → ℂ) (h : Fin M → ℂ) (n : ℕ) :
    linearConvolution N M x h n =
      ∑ j ∈ Finset.range K,
        if j ≤ n then extendNat N x j * extendNat M h (n - j) else 0 := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_subset (fun j hj => ?_) fun j hj hjK => ?_).symm
  · exact Finset.mem_range_succ_iff.mpr (Finset.mem_filter.mp hj).2
  · simp only [Finset.mem_filter, Finset.mem_range] at hj hjK
    rw [extendNat_eq_zero_of_le N x j (by omega), zero_mul]

/-- Transform-free decomposition: for `L ≥ 1`, the full linear convolution is the sum
of the block linear convolutions shifted by their block starts. -/
theorem linearConvolution_eq_sum_shifted_blocks (N L M : ℕ) (hL : 1 ≤ L)
    (x : Fin N → ℂ) (h : Fin M → ℂ) (n : ℕ) :
    linearConvolution N M x h n =
      ∑ b ∈ Finset.range (blockCount N L),
        if b * L ≤ n then linearConvolution L M (block N L x b) h (n - b * L) else 0 := by
  have hsplit : ∀ (F : ℕ → ℂ) (q : ℕ), ∑ j ∈ Finset.range (q * L), F j =
      ∑ b ∈ Finset.range q, ∑ i ∈ Finset.range L, F (b * L + i) := by
    intro F q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [linearConvolution_eq_sum_range (le_blockCount_mul N L hL), hsplit]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [linearConvolution_eq_sum_range le_rfl]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [extendNat_block, ite_eq_left (Finset.mem_range.mp hi), Nat.sub_sub]
    exact if_congr (by omega) rfl rfl
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- Headline: for `L ≥ 1` and `M ≥ 1`, overlap-add with FFT size `Q >= L + M - 1` equals the
full linear convolution at every natural index, including the final `M - 1` tail and beyond
it. -/
theorem overlapAdd_eq_linearConvolution (Q : ℕ) [NeZero Q] (N L M : ℕ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hQ : L + M - 1 ≤ Q) (x : Fin N → ℂ) (h : Fin M → ℂ) :
    overlapAdd Q N L M x h = linearConvolution N M x h := by
  funext n
  have hdecomp := linearConvolution_eq_sum_shifted_blocks N L M hL x h n
  unfold overlapAdd
  rw [hdecomp]
  apply Finset.sum_congr rfl
  intro b _
  have hfb := blockFrame_eq_linearConvolution Q N L M hL hM hQ x h b
  by_cases hb : b * L ≤ n
  · simp only [hb, ↓reduceIte]
    exact congrFun hfb (n - b * L)
  · simp [hb]

/-! ### Boundary cases -/

/-- The length-`n` signal with value `1` at index `k` and `0` elsewhere; it is
zero when `n ≤ k`. -/
private def impulse (n k : ℕ) : Fin n → ℂ :=
  fun i => if i.val = k then 1 else 0

/-- For `k < n`, the zero extension of the length-`n` unit impulse at `k` is `1`
at `k` and `0` at every other natural index. -/
private theorem extendNat_impulse {n k : ℕ} (hk : k < n) (j : ℕ) :
    extendNat n (impulse n k) j = if j = k then 1 else 0 := by
  by_cases hj : j < n
  · simp [extendNat, impulse, hj]
  · rw [extendNat_eq_zero_of_le _ _ _ (by omega), ite_eq_right (by omega)]

/-- For `a < N` and `b < M`, the linear convolution of the length-`N` unit
impulse at `a` and the length-`M` unit impulse at `b` is `1` at index `a + b` and
`0` at every other natural index. -/
private theorem linearConvolution_impulse {N M a b : ℕ} (ha : a < N) (hb : b < M) (n : ℕ) :
    linearConvolution N M (impulse N a) (impulse M b) n = if n = a + b then 1 else 0 := by
  rw [linearConvolution_eq_sum_range le_rfl]
  simp only [extendNat_impulse ha, extendNat_impulse hb]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha) fun j _ hj => by simp [hj]]
  simp only [↓reduceIte, one_mul, ← ite_and]
  exact if_congr (by omega) rfl rfl

/-- For a nonzero FFT size `Q` and `1 ≤ L ≤ N`, overlap-add of the length-`N`
unit impulse at `L - 1`, the end of the first block, with any kernel equals the
frame of block `0` at every natural index. -/
private theorem overlapAdd_impulse (Q : ℕ) [NeZero Q] {N L M : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (h : Fin M → ℂ) (n : ℕ) :
    overlapAdd Q N L M (impulse N (L - 1)) h n =
      blockFrame Q N L M (impulse N (L - 1)) h 0 n := by
  have hcover := le_blockCount_mul N L hL
  have hcount : 0 < blockCount N L := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hcover
    omega
  unfold overlapAdd
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hcount) ?_]
  · simp
  · intro b _ hb
    have hbL := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hb)
    have hzero : ∀ j, zeroExtend L Q (block N L (impulse N (L - 1)) b) j = 0 := by
      intro j
      rw [zeroExtend, extendNat_block, extendNat_impulse (by omega),
        ite_eq_right (show b * L + j.val ≠ L - 1 by omega), ite_self]
    simp [blockFrame, cyclicConvolution, hzero]

/-- The tail is needed: for `N ≥ 1` and a kernel of length at least two, truncating the
output to the input length loses final linear coefficients for some signal and kernel: the
truncated output differs from the linear convolution. -/
theorem truncation_to_input_length_fails (Q : ℕ) [NeZero Q] (N L M : ℕ)
    (hN : 1 ≤ N) (hM : 2 ≤ M) :
    ∃ x : Fin N → ℂ, ∃ h : Fin M → ℂ,
      (fun n => if n < N then overlapAdd Q N L M x h n else 0) ≠
        linearConvolution N M x h := by
  refine ⟨impulse N (N - 1), impulse M (M - 1), fun heq => ?_⟩
  have hcongr := congrFun heq (N - 1 + (M - 1))
  rw [ite_eq_right (by omega), linearConvolution_impulse (by omega) (by omega),
    ite_eq_left rfl] at hcongr
  exact zero_ne_one hcongr

/-- An FFT size below `L + M - 1` gives a wrong output: once the signal
holds a full first block, some signal and kernel make overlap-add differ
from the linear convolution. Two mechanisms are covered. When `Q < L` or
`Q < M`, zero extension to length `Q` keeps only the first `Q` entries of
a block or of the kernel, so input is discarded before the cyclic
convolution and no coefficient need wrap (for example `N = L = 2`,
`M = Q = 1`). When `L ≤ Q` and `M ≤ Q` the failure is circular aliasing,
stated in `overlapAdd_aliases_of_short_fft`. -/
theorem overlapAdd_ne_linearConvolution_of_short_fft (Q : ℕ) [NeZero Q] (N L M : ℕ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hLN : L ≤ N) (hQ : Q < L + M - 1) :
    ∃ x : Fin N → ℂ, ∃ h : Fin M → ℂ,
      overlapAdd Q N L M x h ≠ linearConvolution N M x h := by
  refine ⟨impulse N (L - 1), impulse M (M - 1), fun heq => ?_⟩
  have hcongr := congrFun heq (L - 1 + (M - 1))
  rw [overlapAdd_impulse Q hL hLN, blockFrame, ite_eq_right (by omega),
    linearConvolution_impulse (by omega) (by omega), ite_eq_left rfl] at hcongr
  exact zero_ne_one hcongr

/-- Circular aliasing at a short FFT size. When the block length and the
kernel length both fit the FFT size (`L ≤ Q`, `M ≤ Q`) but `Q < L + M - 1`,
unit impulses at the end of the first block and at the end of the kernel
have last linear coefficient `1` at index `L + M - 2`. Overlap-add wraps it
onto index `L + M - 2 - Q`, where the linear convolution is `0` and
overlap-add returns `1`. -/
theorem overlapAdd_aliases_of_short_fft (Q : ℕ) [NeZero Q] (N L M : ℕ)
    (hLN : L ≤ N) (hLQ : L ≤ Q) (hMQ : M ≤ Q) (hQ : Q < L + M - 1) :
    ∃ x : Fin N → ℂ, ∃ h : Fin M → ℂ,
      linearConvolution N M x h (L + M - 2) = 1 ∧
      linearConvolution N M x h (L + M - 2 - Q) = 0 ∧
      overlapAdd Q N L M x h (L + M - 2 - Q) = 1 := by
  refine ⟨impulse N (L - 1), impulse M (M - 1), ?_, ?_, ?_⟩
  · rw [linearConvolution_impulse (by omega) (by omega), ite_eq_left (by omega)]
  · rw [linearConvolution_impulse (by omega) (by omega), ite_eq_right (by omega)]
  · have hsub : ((L + M - 2 - Q : ℕ) : ZMod Q) - ((L - 1 : ℕ) : ZMod Q) =
        ((M - 1 : ℕ) : ZMod Q) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, show M - 1 + (L - 1) = L + M - 2 - Q + Q by omega,
        Nat.cast_add, ZMod.natCast_self, add_zero]
    have hblock : ∀ j : ZMod Q, zeroExtend L Q (block N L (impulse N (L - 1)) 0) j =
        if j = ((L - 1 : ℕ) : ZMod Q) then 1 else 0 := by
      intro j
      have hj : j = ((L - 1 : ℕ) : ZMod Q) ↔ j.val = L - 1 := by
        rw [← (ZMod.val_injective Q).eq_iff, ZMod.val_natCast_of_lt (by omega)]
      rw [zeroExtend, extendNat_block, extendNat_impulse (by omega), ← ite_and]
      exact if_congr (by rw [hj]; omega) rfl rfl
    rw [overlapAdd_impulse Q (by omega) hLN, blockFrame, ite_eq_left (by omega), cyclicConvolution]
    simp only [hblock, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hsub]
    rw [zeroExtend, ZMod.val_natCast_of_lt (by omega), extendNat_impulse (by omega),
      ite_eq_left rfl]

end CSLibExt.Algorithms.Lean.Fourier.FFT.FiniteOverlapAdd
