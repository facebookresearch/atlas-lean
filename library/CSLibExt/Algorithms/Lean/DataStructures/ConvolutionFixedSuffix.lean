/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum

/-!
# Convolution as a fixed update suffix

A *word-register history* has registers named by natural numbers. An update assigns a word to a
register, or assigns the sum or the product of two registers to a register (`RegisterUpdate`);
a present query reads a register of the current state. A sequence of updates acts on a state by
`runUpdates`.

Over a field $F$ containing a primitive $L$-th root of unity $\omega$, $L = 2^D$, and for vectors
of length $n$ with $2n - 1 \le L$, `convolutionSchedule n D ω` is one fixed sequence of updates,
built from $n$, $D$ and $\omega$ only, that takes $u$ in the registers $0, \dots, n - 1$ and $v$
in the registers $n, \dots, 2n - 1$ to their linear convolution
$(u * v)_k = \sum_{i + j = k} u_i v_j$, $0 \le k \le 2n - 2$, in the registers
`outputRegister n D k` (`runUpdates_convolutionSchedule`). It has at most $8L(D + 1)$ updates
(`length_convolutionSchedule_le`) and names only registers below $8L + 5$
(`registers_convolutionSchedule_lt`). It zero-pads both inputs to length $L$, applies a radix-two
FFT to each (`fftSchedule`, compiled to register updates over blocks of free registers),
multiplies pointwise, applies the FFT with $\omega^{-1}$ and scales by $L^{-1}$; subtraction is
addition after multiplication by the constant $-1$.

`exists_zmod_convolution_fixedSuffix` states this for $F = \mathbb{F}_p$ with
$L = 2^{\lceil \log_2(2n - 1) \rceil}$: exact addition and multiplication modulo $p$, one update
each. Only the primitive root $\omega$ is assumed; no separate divisibility hypothesis on $p$ is
needed.

## References

* [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*][brent2010modern]
* The ATLAS roadmap page *Convolution as a fixed update suffix*, which cites E. D. Demaine,
  J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on Algorithms 3(2),
  Article 13, 2007, §3.1, proof of Theorem 3 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ConvolutionFixedSuffix

open Finset

universe u

/-! ### Word-register histories -/

/-- **Update of a word-register history.** An update assigns the word `w` to the register `r`
(`assign r w`), or assigns to `r` the sum (`add r a b`) or the product (`mul r a b`) of the
registers `a` and `b`. Registers are named by natural numbers.

Source: the ATLAS roadmap page *Convolution as a fixed update suffix*, which cites E. D. Demaine,
J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on Algorithms 3(2),
Article 13, 2007, §3.1, proof of Theorem 3 (not read; unverified). -/
inductive RegisterUpdate (W : Type u) where
  /-- Assign the word `w` to the register `r`. -/
  | assign (r : ℕ) (w : W)
  /-- Assign the sum of the registers `a` and `b` to the register `r`. -/
  | add (r a b : ℕ)
  /-- Assign the product of the registers `a` and `b` to the register `r`. -/
  | mul (r a b : ℕ)

namespace RegisterUpdate

variable {W : Type u}

/-- **Effect of an update on the registers.** The state after the update: only the assigned
register changes, to the word, the sum or the product of the two read registers.

Source: the ATLAS roadmap page *Convolution as a fixed update suffix*, which cites E. D. Demaine,
J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on Algorithms 3(2),
Article 13, 2007, §3.1, proof of Theorem 3 (not read; unverified). -/
def apply [Add W] [Mul W] : RegisterUpdate W → (ℕ → W) → ℕ → W
  | assign r w, s => Function.update s r w
  | add r a b, s => Function.update s r (s a + s b)
  | mul r a b, s => Function.update s r (s a * s b)

/-- **Registers named by an update.** The assigned register and the registers it reads.

Source: derived here. -/
def registers : RegisterUpdate W → List ℕ
  | assign r _ => [r]
  | add r a b => [r, a, b]
  | mul r a b => [r, a, b]

end RegisterUpdate

/-- **Run of a sequence of updates.** The state reached from `s` by applying the updates in
order; a present query then reads a register of this state.

Source: the ATLAS roadmap page *Convolution as a fixed update suffix*, which cites E. D. Demaine,
J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on Algorithms 3(2),
Article 13, 2007, §3.1, proof of Theorem 3 (not read; unverified). -/
def runUpdates {W : Type u} [Add W] [Mul W] (us : List (RegisterUpdate W)) (s : ℕ → W) :
    ℕ → W :=
  us.foldl (fun s u => u.apply s) s

/-- **The empty sequence of updates changes nothing.**

Source: derived here. -/
theorem runUpdates_nil {W : Type u} [Add W] [Mul W] (s : ℕ → W) : runUpdates [] s = s := rfl

/-- **Running two sequences of updates in turn.** Running `us ++ vs` runs `us`, then `vs`.

Source: corollary of Lean's `List.foldl_append`. -/
theorem runUpdates_append {W : Type u} [Add W] [Mul W] (us vs : List (RegisterUpdate W))
    (s : ℕ → W) : runUpdates (us ++ vs) s = runUpdates vs (runUpdates us s) := by
  simp [runUpdates, List.foldl_append]

/-- **Running a sequence that starts with an update.** The first update acts first.

Source: derived here. -/
theorem runUpdates_cons {W : Type u} [Add W] [Mul W] (u : RegisterUpdate W)
    (us : List (RegisterUpdate W)) (s : ℕ → W) :
    runUpdates (u :: us) s = runUpdates us (u.apply s) := rfl

/-! ### Discrete Fourier transforms -/

variable {F : Type u} [Field F]

/-- **Discrete Fourier transform.** For a length $K$, a root $\omega$ and a vector $x$ (its first
$K$ entries), the coefficient $\hat x_k = \sum_{j < K} x_j\,\omega^{jk}$.

Source: [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (Section 2.3.1, equation
(2.1), p. 55)][brent2010modern]. -/
def dft (K : ℕ) (ω : F) (x : ℕ → F) (k : ℕ) : F :=
  ∑ j ∈ range K, x j * ω ^ (j * k)

/-- The transform only reads the first $K$ entries. -/
private theorem dft_congr {K : ℕ} {ω : F} {f g : ℕ → F} (h : ∀ j < K, f j = g j) (k : ℕ) :
    dft K ω f k = dft K ω g k :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

/-- A sum over $j < 2m$ is the sum over the even and the odd indices. -/
private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_succ, sum_range_succ, ih, add_assoc]

/-- **The radix-two splitting of the Fourier transform.** Write
$\hat x_k = \sum_{j < N} x_j\,\omega^{jk}$ for the length-$N$ transform with root $\omega$. If
$\omega^m = -1$, then for every $k$ the transform of length $2m$ at $k$ and at $k + m$ is
$E_k + \omega^k O_k$ and $E_k - \omega^k O_k$, where $E$ and $O$ are the transforms of length $m$
with $\omega^2$ of the entries of even and of odd index.

Source: [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (Section 2.3.2, proof of
Theorem 2.3.1, p. 58)][brent2010modern]. -/
theorem dft_two_mul (m : ℕ) {ω : F} (hω : ω ^ m = -1) (x : ℕ → F) (k : ℕ) :
    dft (2 * m) ω x k = dft m (ω ^ 2) (fun i => x (2 * i)) k +
        ω ^ k * dft m (ω ^ 2) (fun i => x (2 * i + 1)) k ∧
      dft (2 * m) ω x (k + m) = dft m (ω ^ 2) (fun i => x (2 * i)) k -
        ω ^ k * dft m (ω ^ 2) (fun i => x (2 * i + 1)) k := by
  have h2m : ∀ i : ℕ, ω ^ (2 * i * m) = 1 := fun i => by
    rw [show 2 * i * m = m * 2 * i by ring, pow_mul, pow_mul, hω, neg_one_sq, one_pow]
  refine ⟨?_, ?_⟩
  · rw [dft, sum_range_two_mul, sum_add_distrib, dft, dft, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_assoc]
    · refine sum_congr rfl fun i _ => ?_
      rw [← pow_mul, show (2 * i + 1) * k = 2 * (i * k) + k by ring, pow_add, pow_mul]
      ring
  · rw [dft, sum_range_two_mul, sum_add_distrib, dft, dft, mul_sum, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show 2 * i * (k + m) = 2 * (i * k) + 2 * i * m by ring, pow_add, h2m, pow_mul]
      ring
    · refine sum_congr rfl fun i _ => ?_
      rw [show (2 * i + 1) * (k + m) = 2 * (i * k) + 2 * i * m + k + m by ring, pow_add,
        pow_add, pow_add, h2m, hω, pow_mul]
      ring

/-- **Orthogonality of the powers of a primitive root.** For a primitive $K$-th root $\omega$
and $i, j < K$, $\sum_{k < K} \omega^{jk}\,\omega^{-ik}$ is $K$ if $j = i$ and $0$ otherwise.

Source: [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (Section 2.3.1, pp.
55–56)][brent2010modern]. -/
theorem sum_pow_mul_inv_pow {K : ℕ} {ω : F} (hω : IsPrimitiveRoot ω K) {i j : ℕ} (hi : i < K)
    (hj : j < K) :
    ∑ k ∈ range K, ω ^ (j * k) * ω⁻¹ ^ (i * k) = if j = i then (K : F) else 0 := by
  have hK : K ≠ 0 := by omega
  have h0 : ω ≠ 0 := hω.ne_zero hK
  have hterm : ∀ k, ω ^ (j * k) * ω⁻¹ ^ (i * k) = (ω ^ j * ω⁻¹ ^ i) ^ k := fun k => by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [hterm]
  split_ifs with hji
  · subst hji
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    simp
  · have hx1 : ω ^ j * ω⁻¹ ^ i ≠ 1 := by
      intro h
      apply hji
      refine hω.pow_inj hj hi ?_
      calc ω ^ j = ω ^ j * ω⁻¹ ^ i * ω ^ i := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
        _ = ω ^ i := by rw [h, one_mul]
    have hxK : (ω ^ j * ω⁻¹ ^ i) ^ K = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm i, pow_mul, pow_mul, inv_pow,
        hω.pow_eq_one, one_pow, inv_one, one_pow, one_mul]
    have hgeom := geom_sum_mul (ω ^ j * ω⁻¹ ^ i) K
    rw [hxK, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hx1)

/-- **The convolution theorem with zero padding.** Write $\hat x_k = \sum_{j < K} x_j\,\omega^{jk}$
for the length-$K$ transform with root $\omega$. For a primitive $K$-th root $\omega$, vectors
$u, v$ vanishing from index $n$ on, $2n - 1 \le K$ and $i < K$, the transform with
$\omega^{-1}$ of the pointwise product of the transforms of $u$ and $v$ is $K$ times the linear
convolution $\sum_{a + b = i} u_a v_b$: there is no wraparound.

Source: [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (Section 2.3, pp. 54–55,
and Section 2.3.1, pp. 55–56)][brent2010modern] for computing convolutions with three transforms;
the zero padding is from the proof sketch of the ATLAS roadmap page *Convolution as a fixed update
suffix*, and the statement and the proof are derived here. -/
theorem dft_inv_mul_dft {K n : ℕ} {ω : F} (hω : IsPrimitiveRoot ω K) (hn : 2 * n - 1 ≤ K)
    {u v : ℕ → F} (hu : ∀ a, n ≤ a → u a = 0) (hv : ∀ b, n ≤ b → v b = 0) {i : ℕ} (hi : i < K) :
    dft K ω⁻¹ (fun k => dft K ω u k * dft K ω v k) i =
      K * ∑ a ∈ range n, ∑ b ∈ range n, if a + b = i then u a * v b else 0 := by
  have hcut : ∀ (f : ℕ → F), (∀ a, n ≤ a → f a = 0) → n ≤ K →
      ∑ a ∈ range K, f a = ∑ a ∈ range n, f a := fun f hf hnK => by
    rw [← sum_range_add_sum_Ico _ hnK, sum_eq_zero fun a ha => hf a (mem_Ico.mp ha).1,
      add_zero]
  have hnK : n ≤ K := by omega
  have hu' : ∀ k, ∑ a ∈ range K, u a * ω ^ (a * k) = ∑ a ∈ range n, u a * ω ^ (a * k) :=
    fun k => hcut (fun a => u a * ω ^ (a * k)) (fun a ha => by simp [hu a ha]) hnK
  have hv' : ∀ k, ∑ b ∈ range K, v b * ω ^ (b * k) = ∑ b ∈ range n, v b * ω ^ (b * k) :=
    fun k => hcut (fun b => v b * ω ^ (b * k)) (fun b hb => by simp [hv b hb]) hnK
  simp only [dft, hu', hv']
  simp_rw [sum_mul_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hab : a + b < K := by
    have := mem_range.mp ha
    have := mem_range.mp hb
    omega
  have hsum := sum_pow_mul_inv_pow hω hi hab
  calc ∑ k ∈ range K, u a * ω ^ (a * k) * (v b * ω ^ (b * k)) * ω⁻¹ ^ (k * i)
      = u a * v b * ∑ k ∈ range K, ω ^ ((a + b) * k) * ω⁻¹ ^ (i * k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [add_mul, pow_add, mul_comm k i]
        ring
    _ = K * if a + b = i then u a * v b else 0 := by
        rw [hsum]
        split_ifs <;> ring

/-! ### The radix-two FFT as register updates -/

/-- **One butterfly as register updates.** For a root $\omega$, a half-length $m$, registers
`dst`, `e`, `o`, `t`, `m1` and a twiddle index $k$, the five updates, writing $[r]$ for the
register $r$: $[t] \leftarrow \omega^k$; $[t] \leftarrow [t] \cdot [o + k]$;
$[\mathrm{dst} + k] \leftarrow [e + k] + [t]$; $[t] \leftarrow [t] \cdot [m_1]$;
$[\mathrm{dst} + k + m] \leftarrow [e + k] + [t]$.

Source: the butterfly operation of [R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*
(Section 2.3.2, p. 57)][brent2010modern]; subtraction as addition after multiplication by $-1$ is
from the proof sketch of the ATLAS roadmap page *Convolution as a fixed update suffix*; the five
register updates are derived here. -/
def butterfly (ω : F) (m dst e o t m1 k : ℕ) : List (RegisterUpdate F) :=
  [.assign t (ω ^ k), .mul t t (o + k), .add (dst + k) (e + k) t, .mul t t m1,
    .add (dst + k + m) (e + k) t]

/-- **The butterflies of one FFT pass.** The butterflies with twiddle indices $0, \dots, K - 1$,
in order.

Source: derived here. -/
def butterflies (ω : F) (m dst e o t m1 : ℕ) : ℕ → List (RegisterUpdate F)
  | 0 => []
  | K + 1 => butterflies ω m dst e o t m1 K ++ butterfly ω m dst e o t m1 K

/-- **The radix-two FFT as register updates.** For the length $2^d$, a root $\omega$, the source
registers `src j` ($j < 2^d$), a destination register `dst` and a register `sc`: at $d = 0$ one
update writes the sum of the registers `src 0` and `z` to `dst`. At $d + 1$ the schedule is the
schedule of length $2^d$ with root $\omega^2$, source registers `src (2 j)`, destination `sc`
and scratch start `sc + 2^(d+1)`; then the schedule of length $2^d$ with root $\omega^2$, source
registers `src (2 j + 1)`, destination `sc + 2^d` and the same scratch start; then the $2^d$
butterflies (`butterflies`) with root $\omega$ from the registers at `sc` and `sc + 2^d` to the
registers at `dst`, with the temporary register `t` and the multiplier register `m1`.

Source: derived here, after the recursion of [R. P. Brent and P. Zimmermann, *Modern Computer
Arithmetic* (Section 2.3.2, Algorithm 2.2 and Theorem 2.3.1, pp. 57–58)][brent2010modern]. -/
def fftSchedule (t z m1 : ℕ) : (d : ℕ) → F → (ℕ → ℕ) → ℕ → ℕ → List (RegisterUpdate F)
  | 0, _, src, dst, _ => [.add dst (src 0) z]
  | d + 1, ω, src, dst, sc =>
    fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i)) sc (sc + 2 * 2 ^ d) ++
      fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i + 1)) (sc + 2 ^ d) (sc + 2 * 2 ^ d) ++
      butterflies ω (2 ^ d) dst sc (sc + 2 ^ d) t m1 (2 ^ d)

/-- The five updates of one butterfly write the two outputs and change no register outside the
destination block other than the temporary one. -/
private theorem runUpdates_butterfly (ω : F) {m dst e o t m1 k : ℕ} (hk : k < m)
    (he : dst + 2 * m ≤ e) (ho : dst + 2 * m ≤ o) (ht : t < dst) (hm1 : m1 < dst)
    (hm1t : m1 ≠ t) (s : ℕ → F) (hs : s m1 = -1) :
    runUpdates (butterfly ω m dst e o t m1 k) s (dst + k) = s (e + k) + ω ^ k * s (o + k) ∧
      runUpdates (butterfly ω m dst e o t m1 k) s (dst + k + m) =
        s (e + k) - ω ^ k * s (o + k) ∧
      ∀ r, r ≠ dst + k → r ≠ dst + k + m → r ≠ t →
        runUpdates (butterfly ω m dst e o t m1 k) s r = s r := by
  simp only [butterfly, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply,
    Function.update_apply]
  refine ⟨?_, ?_, fun r hr1 hr2 hrt => ?_⟩
  · split_ifs <;> first | omega | ring
  · split_ifs <;> first | omega | (rw [hs]; ring)
  · split_ifs <;> first | omega | rfl

/-- The butterflies of one pass write $E_k + \omega^k O_k$ and $E_k - \omega^k O_k$ to the
destination block and change no other register except the temporary one. -/
private theorem runUpdates_butterflies (ω : F) {m dst e o t m1 : ℕ} (he : dst + 2 * m ≤ e)
    (ho : dst + 2 * m ≤ o) (ht : t < dst) (hm1 : m1 < dst) (hm1t : m1 ≠ t) (s : ℕ → F)
    (hs : s m1 = -1) {K : ℕ} (hK : K ≤ m) :
    (∀ k < K, runUpdates (butterflies ω m dst e o t m1 K) s (dst + k) =
        s (e + k) + ω ^ k * s (o + k) ∧
      runUpdates (butterflies ω m dst e o t m1 K) s (dst + k + m) =
        s (e + k) - ω ^ k * s (o + k)) ∧
      ∀ r, (r < dst ∨ dst + 2 * m ≤ r) → r ≠ t →
        runUpdates (butterflies ω m dst e o t m1 K) s r = s r := by
  induction K with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun r _ _ => rfl⟩
  | succ K ih =>
    obtain ⟨ihv, ihf⟩ := ih (by omega)
    set s₁ := runUpdates (butterflies ω m dst e o t m1 K) s with hs₁
    have hs₁m1 : s₁ m1 = -1 := by rw [ihf m1 (Or.inl hm1) hm1t, hs]
    obtain ⟨hlo, hhi, hfr⟩ := runUpdates_butterfly ω (k := K) (by omega) he ho ht hm1 hm1t s₁
      hs₁m1
    have hread : ∀ k < m, s₁ (e + k) = s (e + k) ∧ s₁ (o + k) = s (o + k) := fun k hk =>
      ⟨ihf _ (Or.inr (by omega)) (by omega), ihf _ (Or.inr (by omega)) (by omega)⟩
    simp only [butterflies, runUpdates_append, ← hs₁]
    refine ⟨fun k hk => ?_, fun r hr hrt => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · obtain ⟨hv1, hv2⟩ := ihv k hk
        rw [hfr _ (by omega) (by omega) (by omega), hfr _ (by omega) (by omega) (by omega),
          hv1, hv2]
        exact ⟨rfl, rfl⟩
      · rw [hlo, hhi, (hread k (by omega)).1, (hread k (by omega)).2]
        exact ⟨rfl, rfl⟩
    · rw [hfr r (by omega) (by omega) hrt, ihf r hr hrt]

/-- **The FFT schedule computes the Fourier transform.** For $\omega$ with
$\omega^{2^{d-1}} = -1$ when $d \ge 1$, source registers, `t`, `z` and `m1` below the destination
block, the source registers, `z` and `m1` all different from `t`, free registers from
`sc ≥ dst + 2^d` on, `z` holding $0$ and `m1` holding $-1$, the
schedule writes $\sum_{j < 2^d} s(\mathrm{src}\,j)\,\omega^{jk}$ to `dst + k` for every
$k < 2^d$, and changes no register below `dst` other than `t`.

Source: derived here; the recursion is that of [R. P. Brent and P. Zimmermann, *Modern Computer
Arithmetic* (Section 2.3.2, proof of Theorem 2.3.1, p. 58)][brent2010modern]. -/
theorem runUpdates_fftSchedule {t z m1 : ℕ} (d : ℕ) {ω : F}
    (hω : d = 0 ∨ ω ^ 2 ^ (d - 1) = -1) {src : ℕ → ℕ} {dst sc : ℕ}
    (hsrc : ∀ j < 2 ^ d, src j < dst ∧ src j ≠ t) (ht : t < dst) (hz : z < dst) (hzt : z ≠ t)
    (hm1 : m1 < dst) (hm1t : m1 ≠ t) (hsc : dst + 2 ^ d ≤ sc) (s : ℕ → F) (hz0 : s z = 0)
    (hs : s m1 = -1) :
    (∀ k < 2 ^ d, runUpdates (fftSchedule t z m1 d ω src dst sc) s (dst + k) =
        dft (2 ^ d) ω (fun j => s (src j)) k) ∧
      ∀ r < dst, r ≠ t → runUpdates (fftSchedule t z m1 d ω src dst sc) s r = s r := by
  induction d generalizing ω src dst sc s with
  | zero =>
    have hd : dst ≠ z := by omega
    refine ⟨fun k hk => ?_, fun r hr _ => ?_⟩
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp [fftSchedule, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply, dft, hz0]
    · simp [fftSchedule, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply,
        show r ≠ dst by omega]
  | succ d ih =>
    have hm : ω ^ 2 ^ d = -1 := by simpa using hω
    have hω2 : d = 0 ∨ (ω ^ 2) ^ 2 ^ (d - 1) = -1 := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · exact Or.inl hd
      · right
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hd, hm]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hpow] at hsrc hsc
    -- The two half transforms.
    obtain ⟨hv₁, hf₁⟩ := ih hω2 (src := fun i => src (2 * i)) (dst := sc) (sc := sc + 2 * 2 ^ d)
      (fun j hj => ⟨by have := hsrc (2 * j) (by omega); omega,
        (hsrc (2 * j) (by omega)).2⟩) (by omega) (by omega) (by omega) (by omega) s hz0 hs
    set s₁ := runUpdates (fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i)) sc
      (sc + 2 * 2 ^ d)) s with hs₁
    have hs₁z : s₁ z = 0 := by rw [hf₁ z (by omega) hzt, hz0]
    have hs₁m1 : s₁ m1 = -1 := by rw [hf₁ m1 (by omega) hm1t, hs]
    obtain ⟨hv₂, hf₂⟩ := ih hω2 (src := fun i => src (2 * i + 1)) (dst := sc + 2 ^ d)
      (sc := sc + 2 * 2 ^ d)
      (fun j hj => ⟨by have := hsrc (2 * j + 1) (by omega); omega,
        (hsrc (2 * j + 1) (by omega)).2⟩) (by omega) (by omega) (by omega) (by omega) s₁ hs₁z
      hs₁m1
    set s₂ := runUpdates (fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i + 1)) (sc + 2 ^ d)
      (sc + 2 * 2 ^ d)) s₁ with hs₂
    have hs₂m1 : s₂ m1 = -1 := by rw [hf₂ m1 (by omega) hm1t, hs₁m1]
    -- The butterflies.
    obtain ⟨hv₃, hf₃⟩ := runUpdates_butterflies ω (m := 2 ^ d) (dst := dst) (e := sc)
      (o := sc + 2 ^ d) (t := t) (m1 := m1) (by omega) (by omega) ht hm1 hm1t s₂ hs₂m1
      (K := 2 ^ d) le_rfl
    have hE : ∀ k < 2 ^ d, s₂ (sc + k) = dft (2 ^ d) (ω ^ 2) (fun i => s (src (2 * i))) k :=
      fun k hk => by rw [hf₂ _ (by omega) (by omega), hv₁ k hk]
    have hO : ∀ k < 2 ^ d, s₂ (sc + 2 ^ d + k) =
        dft (2 ^ d) (ω ^ 2) (fun i => s (src (2 * i + 1))) k := fun k hk => by
      rw [hv₂ k hk]
      simp only [dft]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [hf₁ _ (by have := hsrc (2 * i + 1) (by omega); omega) (hsrc (2 * i + 1) (by omega)).2]
    have hunfold : fftSchedule t z m1 (d + 1) ω src dst sc =
        fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i)) sc (sc + 2 * 2 ^ d) ++
          fftSchedule t z m1 d (ω ^ 2) (fun i => src (2 * i + 1)) (sc + 2 ^ d)
            (sc + 2 * 2 ^ d) ++
          butterflies ω (2 ^ d) dst sc (sc + 2 ^ d) t m1 (2 ^ d) := rfl
    rw [hunfold, runUpdates_append, runUpdates_append, ← hs₁, ← hs₂, hpow]
    refine ⟨fun k hk => ?_, fun r hr hrt => ?_⟩
    · rcases Nat.lt_or_ge k (2 ^ d) with hkm | hkm
      · rw [(hv₃ k hkm).1, hE k hkm, hO k hkm, (dft_two_mul (2 ^ d) hm _ k).1]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 ^ d := ⟨k - 2 ^ d, by omega⟩
        rw [show dst + (k' + 2 ^ d) = dst + k' + 2 ^ d by ring, (hv₃ k' (by omega)).2,
          hE k' (by omega), hO k' (by omega), (dft_two_mul (2 ^ d) hm _ k').2]
    · rw [hf₃ r (Or.inl hr) hrt, hf₂ r (by omega) hrt, hf₁ r (by omega) hrt]

/-- **The number of updates of the FFT schedule.** The schedule of length $2^d$ has
$2^d + \tfrac52 d\,2^d$ updates, stated as $2 \cdot \#\text{updates} = (5d + 2)\,2^d$.

Source: derived here. -/
theorem length_fftSchedule (t z m1 d : ℕ) (ω : F) (src : ℕ → ℕ) (dst sc : ℕ) :
    2 * (fftSchedule t z m1 d ω src dst sc).length = (5 * d + 2) * 2 ^ d := by
  have hb : ∀ (ω : F) (m dst e o : ℕ) (K : ℕ),
      (butterflies ω m dst e o t m1 K).length = 5 * K := fun ω m dst e o K => by
    induction K with
    | zero => rfl
    | succ K ih => simp [butterflies, ih, butterfly]; ring
  induction d generalizing ω src dst sc with
  | zero => simp [fftSchedule]
  | succ d ih =>
    have h1 := ih (ω ^ 2) (fun i => src (2 * i)) sc (sc + 2 * 2 ^ d)
    have h2 := ih (ω ^ 2) (fun i => src (2 * i + 1)) (sc + 2 ^ d) (sc + 2 * 2 ^ d)
    simp only [fftSchedule, List.length_append, hb]
    rw [show 2 ^ (d + 1) = 2 * 2 ^ d by ring]
    linarith

/-- The registers named by the butterflies of one pass. -/
private theorem mem_registers_butterflies (ω : F) {m dst e o t m1 K : ℕ}
    {u : RegisterUpdate F} (hu : u ∈ butterflies ω m dst e o t m1 K) {r : ℕ}
    (hr : r ∈ u.registers) :
    r = t ∨ r = m1 ∨ ∃ k < K, r = o + k ∨ r = e + k ∨ r = dst + k ∨ r = dst + k + m := by
  induction K with
  | zero => simp [butterflies] at hu
  | succ K ih =>
    simp only [butterflies, List.mem_append] at hu
    rcases hu with hu | hu
    · rcases ih hu with h | h | ⟨k, hk, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
    · simp only [butterfly, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
      · exact Or.inl hr
      · rcases hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨K, by omega, Or.inl rfl⟩)
      · rcases hr with rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨K, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact Or.inr (Or.inr ⟨K, by omega, Or.inr (Or.inl rfl)⟩)
        · exact Or.inl rfl
      · rcases hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hr with rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨K, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)
        · exact Or.inr (Or.inr ⟨K, by omega, Or.inr (Or.inl rfl)⟩)
        · exact Or.inl rfl

/-- **Registers named by the FFT schedule are below `sc + 2 · 2^d`.** With source registers, `t`,
`z` and `m1` below the destination block and free registers from `sc ≥ dst + 2^d` on, every
register named by the schedule is below `sc + 2 · 2^d`.

Source: derived here. -/
theorem registers_fftSchedule_lt {t z m1 : ℕ} (d : ℕ) (ω : F) {src : ℕ → ℕ} {dst sc : ℕ}
    (hsrc : ∀ j < 2 ^ d, src j < dst) (ht : t < dst) (hz : z < dst) (hm1 : m1 < dst)
    (hsc : dst + 2 ^ d ≤ sc) :
    ∀ u ∈ fftSchedule t z m1 d ω src dst sc, ∀ r ∈ u.registers, r < sc + 2 * 2 ^ d := by
  induction d generalizing ω src dst sc with
  | zero =>
    intro u hu r hr
    simp only [fftSchedule, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
    have := hsrc 0 (by norm_num)
    rcases hr with rfl | rfl | rfl <;> omega
  | succ d ih =>
    intro u hu r hr
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hpow] at hsrc hsc
    rw [hpow]
    simp only [fftSchedule, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · have := ih (ω ^ 2) (src := fun i => src (2 * i)) (dst := sc) (sc := sc + 2 * 2 ^ d)
        (fun j hj => by have := hsrc (2 * j) (by omega); omega) (by omega) (by omega)
        (by omega) (by omega) u hu r hr
      omega
    · have := ih (ω ^ 2) (src := fun i => src (2 * i + 1)) (dst := sc + 2 ^ d)
        (sc := sc + 2 * 2 ^ d) (fun j hj => by have := hsrc (2 * j + 1) (by omega); omega)
        (by omega) (by omega) (by omega) (by omega) u hu r hr
      omega
    · rcases mem_registers_butterflies ω hu hr with h | h | ⟨k, hk, h⟩
      · omega
      · omega
      · omega

/-! ### Blocks of products -/

/-- **A block of products.** The updates `w + k ← a k · b k` for $k < K$, in order.

Source: derived here. -/
def mulBlock (w : ℕ) (a b : ℕ → ℕ) : ℕ → List (RegisterUpdate F)
  | 0 => []
  | K + 1 => mulBlock w a b K ++ [.mul (w + K) (a K) (b K)]

/-- **A block of products writes the products.** If the read registers are below `w`, the block
writes $s(a_k)\,s(b_k)$ to `w + k` for $k < K$ and changes no register below `w`.

Source: derived here. -/
theorem runUpdates_mulBlock (w : ℕ) {a b : ℕ → ℕ} {K : ℕ} (ha : ∀ k < K, a k < w)
    (hb : ∀ k < K, b k < w) (s : ℕ → F) :
    (∀ k < K, runUpdates (mulBlock w a b K) s (w + k) = s (a k) * s (b k)) ∧
      ∀ r < w, runUpdates (mulBlock w a b K) s r = s r := by
  induction K with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun r _ => rfl⟩
  | succ K ih =>
    obtain ⟨ihv, ihf⟩ := ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega))
    simp only [mulBlock, runUpdates_append, runUpdates_cons, runUpdates_nil,
      RegisterUpdate.apply]
    refine ⟨fun k hk => ?_, fun r hr => ?_⟩
    · rw [ihf _ (ha K (by omega)), ihf _ (hb K (by omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [Function.update_of_ne (by omega), ihv k hk]
      · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), ihf r hr]

omit [Field F] in
/-- **Registers of a block of products.** Each register named by the block is `w + k`, `a k` or
`b k` for some $k < K$.

Source: derived here. -/
theorem registers_mulBlock (w : ℕ) (a b : ℕ → ℕ) (K : ℕ) :
    ∀ u ∈ (mulBlock w a b K : List (RegisterUpdate F)), ∀ r ∈ u.registers,
      ∃ k < K, r = w + k ∨ r = a k ∨ r = b k := by
  induction K with
  | zero => simp [mulBlock]
  | succ K ih =>
    intro u hu r hr
    simp only [mulBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | rfl
    · obtain ⟨k, hk, h⟩ := ih u hu r hr
      exact ⟨k, by omega, h⟩
    · simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
      exact ⟨K, by omega, hr⟩

omit [Field F] in
/-- **Length of a block of products.** The block has $K$ updates.

Source: derived here. -/
theorem length_mulBlock (w : ℕ) (a b : ℕ → ℕ) (K : ℕ) :
    (mulBlock w a b K : List (RegisterUpdate F)).length = K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [mulBlock, ih]

/-! ### The convolution schedule -/

/-- **Linear convolution.** For vectors $u, v$ of length $n$, the coefficient
$(u * v)_k = \sum_{i + j = k} u_i v_j$.

Source: the ATLAS roadmap page *Convolution as a fixed update suffix*. -/
def linearConvolution {n : ℕ} (u v : Fin n → F) (k : ℕ) : F :=
  ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + j = k then u i * v j else 0

/-- **The output registers.** For $n$, $D$ and $k$, the register $2n + 4 + 6 \cdot 2^D + k$, the
$k$-th register of the output block of the convolution schedule.

Source: derived here. -/
def outputRegister (n D k : ℕ) : ℕ := 2 * n + 4 + 6 * 2 ^ D + k

/-- **The convolution schedule.** For length-$n$ inputs in the registers $0, \dots, n - 1$ ($u$)
and $n, \dots, 2n - 1$ ($v$), $L = 2^D$ and a root $\omega$, with the registers $2n$ (zero),
$2n + 1$ ($-1$), $2n + 2$ ($L^{-1}$, the field inverse of $L$, read as $0$ when $L = 0$ in the
field) and $2n + 3$ (temporary), and the blocks of $L$ registers
$\hat u$, $\hat v$, $w$, $c$ from $2n + 4$ on, free registers from $2n + 4 + 4L$ on and the
output block from $2n + 4 + 6L$ on: assign the three constants; run the FFT schedule
(`fftSchedule`) of length $L$ with root $\omega$ on the registers $0, \dots, n - 1$, with the
register $2n$ in place of the indices from $n$ on, into the block $\hat u$, and likewise on the
registers $n, \dots, 2n - 1$ into the block $\hat v$; multiply the blocks $\hat u$ and $\hat v$
entrywise into $w$; run the FFT schedule with root $\omega^{-1}$ on $w$ into $c$; and multiply each
register $2n + 4 + 3L + k$, $k < 2n - 1$, by the register $2n + 2$ into the $k$-th output
register. When $2n - 1 \le L$ and $\omega$ is a primitive $L$-th root of unity, the blocks
$\hat u$ and $\hat v$ then hold the transforms of the zero-padded inputs, $w$ their pointwise
product, the register $2n + 4 + 3L + k$ the coefficient $c_k = L\,(u * v)_k$ for $k < 2n - 1$,
where $(u * v)_k = \sum_{i + j = k} u_i v_j$, and the output block the linear convolution
(`runUpdates_convolutionSchedule`).

Source: the schedule in the proof sketch of the ATLAS roadmap page *Convolution as a fixed update
suffix* (zero padding, two forward transforms, pointwise products, the transform with $\omega^{-1}$
and scaling by $L^{-1}$), which cites E. D. Demaine, J. Iacono and S. Langerman, *Retroactive data
structures*, ACM Transactions on Algorithms 3(2), Article 13, 2007, §3.1, proof of Theorem 3
(not read; unverified); the register layout is derived here. -/
def convolutionSchedule (n D : ℕ) (ω : F) : List (RegisterUpdate F) :=
  [.assign (2 * n) 0, .assign (2 * n + 1) (-1), .assign (2 * n + 2) ((2 ^ D : ℕ) : F)⁻¹] ++
    fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω (fun j => if j < n then j else 2 * n)
      (2 * n + 4) (2 * n + 4 + 4 * 2 ^ D) ++
    fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω (fun j => if j < n then n + j else 2 * n)
      (2 * n + 4 + 2 ^ D) (2 * n + 4 + 4 * 2 ^ D) ++
    mulBlock (2 * n + 4 + 2 * 2 ^ D) (fun k => 2 * n + 4 + k) (fun k => 2 * n + 4 + 2 ^ D + k)
      (2 ^ D) ++
    fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω⁻¹ (fun j => 2 * n + 4 + 2 * 2 ^ D + j)
      (2 * n + 4 + 3 * 2 ^ D) (2 * n + 4 + 4 * 2 ^ D) ++
    mulBlock (2 * n + 4 + 6 * 2 ^ D) (fun k => 2 * n + 4 + 3 * 2 ^ D + k) (fun _ => 2 * n + 2)
      (2 * n - 1)

/-- A primitive $2^D$-th root with $D \ge 1$ has $\omega^{2^{D-1}} = -1$. -/
private theorem pow_two_pow_pred {D : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (2 ^ D)) :
    D = 0 ∨ ω ^ 2 ^ (D - 1) = -1 := by
  rcases Nat.eq_zero_or_pos D with h | h
  · exact Or.inl h
  · right
    have h2 := hω.pow_of_dvd (p := 2 ^ (D - 1)) (by positivity)
      (pow_dvd_pow 2 (Nat.sub_le D 1))
    rw [Nat.pow_div (Nat.sub_le D 1) (by norm_num), Nat.sub_sub_self h, pow_one] at h2
    exact h2.eq_neg_one_of_two_right

/-- **The convolution schedule computes the linear convolution.** Over a field with a primitive
$2^D$-th root $\omega$, for $2n - 1 \le 2^D$ and every state holding $u$ in the registers
$0, \dots, n - 1$ and $v$ in the registers $n, \dots, 2n - 1$, the schedule leaves
$(u * v)_k = \sum_{i + j = k} u_i v_j$ in the register $2n + 4 + 6 \cdot 2^D + k$ for every
$k < 2n - 1$. The other registers may hold anything at the start.

Source: the construction of the ATLAS roadmap page *Convolution as a fixed update suffix*, which
states it over $\mathbb{F}_p$ and cites E. D. Demaine, J. Iacono and S. Langerman, *Retroactive data
structures*, ACM Transactions on Algorithms 3(2), Article 13, 2007, §3.1, proof of Theorem 3
(not read; unverified); the statement for any field with a primitive $2^D$-th root and the proof are
derived here, from the convolution theorem of [R. P. Brent and P. Zimmermann, *Modern Computer
Arithmetic* (Section 2.3, pp. 54–55)][brent2010modern], the transform and its inversion of
[R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (Section 2.3.1, equation (2.1),
pp. 55–56)][brent2010modern] and the FFT recursion of [R. P. Brent and P. Zimmermann, *Modern
Computer Arithmetic* (Section 2.3.2, Algorithm 2.2 and Theorem 2.3.1,
pp. 57–58)][brent2010modern]. -/
theorem runUpdates_convolutionSchedule {n D : ℕ} (hn : 2 * n - 1 ≤ 2 ^ D) {ω : F}
    (hω : IsPrimitiveRoot ω (2 ^ D)) (u v : Fin n → F) (s : ℕ → F)
    (hu : ∀ i : Fin n, s i = u i) (hv : ∀ i : Fin n, s (n + i) = v i) {k : ℕ}
    (hk : k < 2 * n - 1) :
    runUpdates (convolutionSchedule n D ω) s (outputRegister n D k) = linearConvolution u v k := by
  have hL : 0 < 2 ^ D := by positivity
  have : NeZero (2 ^ D) := ⟨hL.ne'⟩
  have hLF : ((2 ^ D : ℕ) : F) ≠ 0 := (hω.neZero').out
  -- The constants.
  set s₁ := runUpdates [.assign (2 * n) 0, .assign (2 * n + 1) (-1),
    .assign (2 * n + 2) ((2 ^ D : ℕ) : F)⁻¹] s with hs₁
  have hs₁z : s₁ (2 * n) = 0 := by
    simp [hs₁, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply]
  have hs₁m : s₁ (2 * n + 1) = -1 := by
    simp [hs₁, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply]
  have hs₁l : s₁ (2 * n + 2) = ((2 ^ D : ℕ) : F)⁻¹ := by
    simp [hs₁, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply]
  have hs₁in : ∀ r < 2 * n, s₁ r = s r := fun r hr => by
    simp [hs₁, runUpdates_cons, runUpdates_nil, RegisterUpdate.apply,
      show r ≠ 2 * n by omega, show r ≠ 2 * n + 1 by omega, show r ≠ 2 * n + 2 by omega]
  -- The padded inputs.
  set pu : ℕ → F := fun j => if h : j < n then u ⟨j, h⟩ else 0 with hpu
  set pv : ℕ → F := fun j => if h : j < n then v ⟨j, h⟩ else 0 with hpv
  have hsu : ∀ j, s₁ (if j < n then j else 2 * n) = pu j := fun j => by
    by_cases hj : j < n
    · have h1 : (if j < n then j else 2 * n) = j := by simp [hj]
      rw [h1, hs₁in j (by omega)]
      simp only [hpu, hj, dite_true]
      exact hu ⟨j, hj⟩
    · have h1 : (if j < n then j else 2 * n) = 2 * n := by simp [hj]
      rw [h1, hs₁z]
      simp [hpu, hj]
  have hsv : ∀ j, s₁ (if j < n then n + j else 2 * n) = pv j := fun j => by
    by_cases hj : j < n
    · have h1 : (if j < n then n + j else 2 * n) = n + j := by simp [hj]
      rw [h1, hs₁in (n + j) (by omega)]
      simp only [hpv, hj, dite_true]
      exact hv ⟨j, hj⟩
    · have h1 : (if j < n then n + j else 2 * n) = 2 * n := by simp [hj]
      rw [h1, hs₁z]
      simp [hpv, hj]
  -- The transform of `u`.
  obtain ⟨hv₂, hf₂⟩ := runUpdates_fftSchedule (t := 2 * n + 3) (z := 2 * n) (m1 := 2 * n + 1) D
    (pow_two_pow_pred hω) (src := fun j => if j < n then j else 2 * n) (dst := 2 * n + 4)
    (sc := 2 * n + 4 + 4 * 2 ^ D) (fun j _ => by split_ifs <;> omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) s₁ hs₁z hs₁m
  set s₂ := runUpdates (fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω
    (fun j => if j < n then j else 2 * n) (2 * n + 4) (2 * n + 4 + 4 * 2 ^ D)) s₁ with hs₂
  have hs₂below : ∀ r < 2 * n + 3, s₂ r = s₁ r := fun r hr => hf₂ r (by omega) (by omega)
  -- The transform of `v`.
  obtain ⟨hv₃, hf₃⟩ := runUpdates_fftSchedule (t := 2 * n + 3) (z := 2 * n) (m1 := 2 * n + 1) D
    (pow_two_pow_pred hω) (src := fun j => if j < n then n + j else 2 * n)
    (dst := 2 * n + 4 + 2 ^ D) (sc := 2 * n + 4 + 4 * 2 ^ D)
    (fun j _ => by split_ifs <;> omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) s₂ (by rw [hs₂below _ (by omega), hs₁z])
    (by rw [hs₂below _ (by omega), hs₁m])
  set s₃ := runUpdates (fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω
    (fun j => if j < n then n + j else 2 * n) (2 * n + 4 + 2 ^ D) (2 * n + 4 + 4 * 2 ^ D)) s₂
    with hs₃
  -- The pointwise products.
  obtain ⟨hv₄, hf₄⟩ := runUpdates_mulBlock (2 * n + 4 + 2 * 2 ^ D)
    (a := fun k => 2 * n + 4 + k) (b := fun k => 2 * n + 4 + 2 ^ D + k) (K := 2 ^ D)
    (fun k hk => by omega) (fun k hk => by omega) s₃
  set s₄ := runUpdates (mulBlock (2 * n + 4 + 2 * 2 ^ D) (fun k => 2 * n + 4 + k)
    (fun k => 2 * n + 4 + 2 ^ D + k) (2 ^ D)) s₃ with hs₄
  have hs₄below : ∀ r < 2 * n + 3, s₄ r = s₁ r := fun r hr => by
    rw [hf₄ r (by omega), hf₃ r (by omega) (by omega), hs₂below r hr]
  -- The transform with the inverse root.
  obtain ⟨hv₅, hf₅⟩ := runUpdates_fftSchedule (t := 2 * n + 3) (z := 2 * n) (m1 := 2 * n + 1) D
    (pow_two_pow_pred hω.inv) (src := fun j => 2 * n + 4 + 2 * 2 ^ D + j)
    (dst := 2 * n + 4 + 3 * 2 ^ D) (sc := 2 * n + 4 + 4 * 2 ^ D)
    (fun j hj => by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s₄
    (by rw [hs₄below _ (by omega), hs₁z]) (by rw [hs₄below _ (by omega), hs₁m])
  set s₅ := runUpdates (fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω⁻¹
    (fun j => 2 * n + 4 + 2 * 2 ^ D + j) (2 * n + 4 + 3 * 2 ^ D) (2 * n + 4 + 4 * 2 ^ D)) s₄
    with hs₅
  -- The scaling.
  obtain ⟨hv₆, -⟩ := runUpdates_mulBlock (2 * n + 4 + 6 * 2 ^ D)
    (a := fun k => 2 * n + 4 + 3 * 2 ^ D + k) (b := fun _ => 2 * n + 2) (K := 2 * n - 1)
    (fun k hk => by omega) (fun k hk => by omega) s₅
  have hunfold : convolutionSchedule n D ω =
      [.assign (2 * n) 0, .assign (2 * n + 1) (-1), .assign (2 * n + 2) ((2 ^ D : ℕ) : F)⁻¹] ++
        fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω (fun j => if j < n then j else 2 * n)
          (2 * n + 4) (2 * n + 4 + 4 * 2 ^ D) ++
        fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω
          (fun j => if j < n then n + j else 2 * n) (2 * n + 4 + 2 ^ D)
          (2 * n + 4 + 4 * 2 ^ D) ++
        mulBlock (2 * n + 4 + 2 * 2 ^ D) (fun k => 2 * n + 4 + k)
          (fun k => 2 * n + 4 + 2 ^ D + k) (2 ^ D) ++
        fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω⁻¹ (fun j => 2 * n + 4 + 2 * 2 ^ D + j)
          (2 * n + 4 + 3 * 2 ^ D) (2 * n + 4 + 4 * 2 ^ D) ++
        mulBlock (2 * n + 4 + 6 * 2 ^ D) (fun k => 2 * n + 4 + 3 * 2 ^ D + k)
          (fun _ => 2 * n + 2) (2 * n - 1) := rfl
  rw [hunfold, outputRegister]
  simp only [runUpdates_append, ← hs₁, ← hs₂, ← hs₃, ← hs₄, ← hs₅]
  rw [hv₆ k hk, hf₅ (2 * n + 2) (by omega) (by omega), hs₄below (2 * n + 2) (by omega), hs₁l,
    hv₅ k (by omega)]
  -- The values of the pointwise products.
  have hU : ∀ j < 2 ^ D, s₂ (2 * n + 4 + j) = dft (2 ^ D) ω pu j := fun j hj => by
    rw [hv₂ j hj]
    exact dft_congr (fun i _ => hsu i) j
  have hV : ∀ j < 2 ^ D, s₃ (2 * n + 4 + 2 ^ D + j) = dft (2 ^ D) ω pv j := fun j hj => by
    rw [hv₃ j hj]
    exact dft_congr (fun i _ => by
      rw [hs₂below (if i < n then n + i else 2 * n) (by split_ifs <;> omega), hsv i]) j
  have hw : ∀ j < 2 ^ D,
      s₄ (2 * n + 4 + 2 * 2 ^ D + j) = dft (2 ^ D) ω pu j * dft (2 ^ D) ω pv j := fun j hj => by
    rw [hv₄ j hj, hf₃ (2 * n + 4 + j) (by omega) (by omega), hU j hj, hV j hj]
  have hdft : dft (2 ^ D) ω⁻¹ (fun j => s₄ (2 * n + 4 + 2 * 2 ^ D + j)) k =
      dft (2 ^ D) ω⁻¹ (fun j => dft (2 ^ D) ω pu j * dft (2 ^ D) ω pv j) k :=
    dft_congr hw k
  rw [hdft, dft_inv_mul_dft hω hn (fun a ha => by simp [hpu, show ¬ a < n by omega])
    (fun b hb => by simp [hpv, show ¬ b < n by omega]) (by omega)]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hLF, one_mul, linearConvolution]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp [hpu, hpv, i.isLt, j.isLt]

/-- **The number of updates of the convolution schedule.** For $2n - 1 \le L = 2^D$, the
schedule has at most $8L(D + 1)$ updates.

Source: derived here. -/
theorem length_convolutionSchedule_le {n D : ℕ} (hn : 2 * n - 1 ≤ 2 ^ D) (ω : F) :
    (convolutionSchedule n D ω).length ≤ 8 * 2 ^ D * (D + 1) := by
  simp only [convolutionSchedule, List.length_append, length_mulBlock, List.length_cons,
    List.length_nil]
  have h1 := length_fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω
    (fun j => if j < n then j else 2 * n) (2 * n + 4) (2 * n + 4 + 4 * 2 ^ D)
  have h2 := length_fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω
    (fun j => if j < n then n + j else 2 * n) (2 * n + 4 + 2 ^ D) (2 * n + 4 + 4 * 2 ^ D)
  have h3 := length_fftSchedule (2 * n + 3) (2 * n) (2 * n + 1) D ω⁻¹
    (fun j => 2 * n + 4 + 2 * 2 ^ D + j) (2 * n + 4 + 3 * 2 ^ D) (2 * n + 4 + 4 * 2 ^ D)
  have hL : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  nlinarith

/-- **The convolution schedule uses $O(L)$ registers.** For $2n - 1 \le L = 2^D$, every
register named by the schedule, and every input and output register, is below $8L + 5$.

Source: derived here. -/
theorem registers_convolutionSchedule_lt {n D : ℕ} (hn : 2 * n - 1 ≤ 2 ^ D) (ω : F) :
    (∀ u ∈ convolutionSchedule n D ω, ∀ r ∈ u.registers, r < 8 * 2 ^ D + 5) ∧
      2 * n ≤ 8 * 2 ^ D + 5 ∧ ∀ k < 2 * n - 1, outputRegister n D k < 8 * 2 ^ D + 5 := by
  refine ⟨fun u hu r hr => ?_, by omega, fun k hk => by simp only [outputRegister]; omega⟩
  simp only [convolutionSchedule, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with (((((rfl | rfl | rfl) | hu) | hu) | hu) | hu) | hu
  · simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · simp only [RegisterUpdate.registers, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · have := registers_fftSchedule_lt D ω (fun j _ => by split_ifs <;> omega) (by omega)
      (by omega) (by omega) (by omega) u hu r hr
    omega
  · have := registers_fftSchedule_lt D ω (fun j _ => by split_ifs <;> omega) (by omega)
      (by omega) (by omega) (by omega) u hu r hr
    omega
  · obtain ⟨k, hk, h⟩ := registers_mulBlock _ _ _ _ u hu r hr
    omega
  · have := registers_fftSchedule_lt D ω⁻¹ (fun j hj => by omega) (by omega)
      (by omega) (by omega) (by omega) u hu r hr
    omega
  · obtain ⟨k, hk, h⟩ := registers_mulBlock _ _ _ _ u hu r hr
    omega

/-! ### The prime-field instance -/

/-- **Convolution as a fixed update suffix over $\mathbb{F}_p$.** Let $p$ be a prime, $n$ a
natural number (the length of the input vectors), $D$ the least natural number with
$2n - 1 \le 2^D$ (so $D = \lceil \log_2(2n - 1) \rceil$ for $n \ge 1$, and $D = 0$ for
$n = 0$), $L = 2^D$, and $\omega \in \mathbb{F}_p$ a primitive $L$-th root of unity. There is a
sequence of at most $8L(D + 1)$ updates, each an assignment of a residue or an exact sum or
product modulo $p$ of two registers, naming only registers below $8L + 5$, and output registers
below $8L + 5$, such that for all $u, v \in \mathbb{F}_p^n$ and every state holding $u$ in the
registers $0, \dots, n - 1$ and $v$ in the registers $n, \dots, 2n - 1$, the run leaves
$(u * v)_k = \sum_{i + j = k} u_i v_j$ in the $k$-th output register for every $k < 2n - 1$. The
sequence depends on $n$, $p$ and $\omega$ only.

Source: the ATLAS roadmap page *Convolution as a fixed update suffix*, which cites E. D. Demaine,
J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on Algorithms 3(2),
Article 13, 2007, §3.1, proof of Theorem 3 (not read; unverified); the explicit bounds and the proof
are derived here; the transforms are those of [R. P. Brent and P. Zimmermann, *Modern Computer
Arithmetic* (Sections 2.3.1–2.3.2, equation (2.1) and Theorems 2.3.1–2.3.2,
pp. 55–59)][brent2010modern]. -/
theorem exists_zmod_convolution_fixedSuffix {p : ℕ} [Fact p.Prime] (n : ℕ) {ω : ZMod p}
    (hω : IsPrimitiveRoot ω (2 ^ Nat.clog 2 (2 * n - 1))) :
    ∃ (us : List (RegisterUpdate (ZMod p))) (out : ℕ → ℕ),
      us.length ≤ 8 * 2 ^ Nat.clog 2 (2 * n - 1) * (Nat.clog 2 (2 * n - 1) + 1) ∧
      (∀ u ∈ us, ∀ r ∈ u.registers, r < 8 * 2 ^ Nat.clog 2 (2 * n - 1) + 5) ∧
      (∀ k < 2 * n - 1, out k < 8 * 2 ^ Nat.clog 2 (2 * n - 1) + 5) ∧
      ∀ (u v : Fin n → ZMod p) (s : ℕ → ZMod p), (∀ i : Fin n, s i = u i) →
        (∀ i : Fin n, s (n + i) = v i) →
          ∀ k < 2 * n - 1, runUpdates us s (out k) = linearConvolution u v k := by
  have hn : 2 * n - 1 ≤ 2 ^ Nat.clog 2 (2 * n - 1) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨hreg, -, hout⟩ := registers_convolutionSchedule_lt hn ω
  exact ⟨convolutionSchedule n _ ω, outputRegister n _, length_convolutionSchedule_le hn ω,
    hreg, hout, fun u v s hu hv k hk => runUpdates_convolutionSchedule hn hω u v s hu hv hk⟩

end Cslib.Algorithms.Lean.ConvolutionFixedSuffix
