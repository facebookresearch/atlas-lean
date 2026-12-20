/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Loop
public import CSLibExt.Computability.Complexity.NisanWigderson.Bits

/-!
# Polynomial-time primitives on unary numbers, bit masks and tables

Polynomial-time maps on raw bit strings used by the Nisan–Wigderson seed list, each built from
the guarded loops of `CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Loop`. Numbers are
unary: a bit string stands for its length.

* `logCount`: from a string of length $m$, one of length $\lfloor \log_2 m \rfloor + 1$ (zero for
  $m = 0$), by repeated halving.
* `mulU`, `powU`, `repU`: unary products, powers and multiples.
* `zipL`: the concatenation of $\mathrm{op}(u_i, v_i)$ over two strings read in lockstep.
* `inc`: binary increment of a fixed-width counter, least significant bit first.
* `lookupB`: entry $\sum_j b_j 2^j$ of a table, read by repeatedly keeping the entries of one
  parity.
* `takeFrames`: the first $|c|$ records of a list of records.
* `pow2U`: a string of length $2^{|k|}$, when a pad of length at least $2 \cdot 2^{|k|}$ is given.

Loops whose values grow by a bounded amount per step are bounded with
`runLoop_eq_of_growth`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§1.5,
  Definition 1.20)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.SeedList

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

set_option autoImplicit false

/-! ### Records of fixed arity -/

private theorem polyPk1 {f₀ : List Bool → List Bool} (h₀ : IsPolyTime f₀) :
    IsPolyTime fun s => pk [f₀ s] :=
  polyPack h₀ (polyConst [])

/-- **Records of two fields.** The record of two polynomial-time fields is polynomial-time. -/
theorem polyPk2 {f₀ f₁ : List Bool → List Bool} (h₀ : IsPolyTime f₀) (h₁ : IsPolyTime f₁) :
    IsPolyTime fun s => pk [f₀ s, f₁ s] :=
  polyPack h₀ (polyPk1 h₁)

private theorem polyPk3 {f₀ f₁ f₂ : List Bool → List Bool} (h₀ : IsPolyTime f₀) (h₁ : IsPolyTime f₁)
    (h₂ : IsPolyTime f₂) : IsPolyTime fun s => pk [f₀ s, f₁ s, f₂ s] :=
  polyPack h₀ (polyPk2 h₁ h₂)

/-- **Records of four fields.** The record of four polynomial-time fields is polynomial-time. -/
theorem polyPk4 {f₀ f₁ f₂ f₃ : List Bool → List Bool} (h₀ : IsPolyTime f₀) (h₁ : IsPolyTime f₁)
    (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) : IsPolyTime fun s => pk [f₀ s, f₁ s, f₂ s, f₃ s] :=
  polyPack h₀ (polyPk3 h₁ h₂ h₃)

/-- **Records of five fields.** The record of five polynomial-time fields is polynomial-time. -/
theorem polyPk5 {f₀ f₁ f₂ f₃ f₄ : List Bool → List Bool} (h₀ : IsPolyTime f₀)
    (h₁ : IsPolyTime f₁) (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) (h₄ : IsPolyTime f₄) :
    IsPolyTime fun s => pk [f₀ s, f₁ s, f₂ s, f₃ s, f₄ s] :=
  polyPack h₀ (polyPk4 h₁ h₂ h₃ h₄)

private theorem polyPk6 {f₀ f₁ f₂ f₃ f₄ f₅ : List Bool → List Bool} (h₀ : IsPolyTime f₀)
    (h₁ : IsPolyTime f₁) (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) (h₄ : IsPolyTime f₄)
    (h₅ : IsPolyTime f₅) : IsPolyTime fun s => pk [f₀ s, f₁ s, f₂ s, f₃ s, f₄ s, f₅ s] :=
  polyPack h₀ (polyPk5 h₁ h₂ h₃ h₄ h₅)

private theorem polyPk7 {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : List Bool → List Bool} (h₀ : IsPolyTime f₀)
    (h₁ : IsPolyTime f₁) (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) (h₄ : IsPolyTime f₄)
    (h₅ : IsPolyTime f₅) (h₆ : IsPolyTime f₆) :
    IsPolyTime fun s => pk [f₀ s, f₁ s, f₂ s, f₃ s, f₄ s, f₅ s, f₆ s] :=
  polyPack h₀ (polyPk6 h₁ h₂ h₃ h₄ h₅ h₆)

/-- **Boolean operations of polynomial-time tests.** For polynomial-time tests $a$ and $b$ on bit
strings and any map $\mathrm{op}$ from pairs of Booleans to bit strings, the map
$s \mapsto \mathrm{op}(a(s), b(s))$ is polynomial-time. -/
theorem polyOp2 {a b : List Bool → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (op : Bool → Bool → List Bool) : IsPolyTime fun s => op (a s) (b s) := by
  have e : (fun s => op (a s) (b s)) = fun s => if a s then
      (if b s then op true true else op true false) else
      (if b s then op false true else op false false) := by
    funext s
    cases a s <;> cases b s <;> rfl
  rw [e]
  exact polyIte ha (polyIte hb (polyConst _) (polyConst _)) (polyIte hb (polyConst _) (polyConst _))

private theorem isEmpty_eq_decide (l : List Bool) : l.isEmpty = decide (l.length = 0) := by
  cases l <;> simp

/-! ### Growth bounds -/

private theorem fld_succ (i : ℕ) (s : List Bool) : fld (i + 1) s = fld i (afterFrame s) := by
  simp [fld, Function.iterate_succ_apply]

private theorem fld_zero (s : List Bool) : fld 0 s = firstFrame s := rfl

/-- **Fields of a bit string fit in it.** For every bit string $s$ and every $k$, the lengths of the
self-delimiting forms of the first $k$ fields of $s$ add up to at most $|s| + k$. -/
theorem sum_fld_le : ∀ (k : ℕ) (s : List Bool),
    ((List.range k).map fun i => 2 * (fld i s).length + 1).sum ≤ s.length + k := by
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have h₁ := ih (afterFrame s)
    have h₂ := length_frames s
    have e : (List.range k).map ((fun i => 2 * (fld i s).length + 1) ∘ Nat.succ) =
        (List.range k).map fun i => 2 * (fld i (afterFrame s)).length + 1 := by
      apply List.map_congr_left
      intro i _
      simp [fld_succ]
    rw [e, fld_zero]
    omega

private theorem length_iterate_le_of_growth {g : List Bool → List Bool} {c : List Bool → ℕ}
    (hc : ∀ s, c (g s) ≤ c s) (hg : ∀ s, (g s).length ≤ s.length + c s) :
    ∀ (i : ℕ) (s : List Bool), (g^[i] s).length ≤ s.length + i * c s := by
  intro i
  induction i with
  | zero => intro s; simp
  | succ i ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have h₁ := ih (g s)
    have h₂ := hg s
    have h₃ : i * c (g s) ≤ i * c s := Nat.mul_le_mul_left i (hc s)
    rw [Nat.succ_mul]
    omega

/-- **Guarded loops with bounded growth.** If each step of $g$ lengthens a bit string $s'$ by at
most $c(s')$, where $c$ does not increase along steps, and
$|s| + |F(s)| \cdot c(s) \le |B(s)|$, then the guarded loop computes $g^{|F(s)|}(s)$. -/
theorem runLoop_eq_of_growth {g F B : List Bool → List Bool} {c : List Bool → ℕ}
    (hc : ∀ s, c (g s) ≤ c s) (hg : ∀ s, (g s).length ≤ s.length + c s) (s : List Bool)
    (hB : s.length + (F s).length * c s ≤ (B s).length) :
    runLoop g F B s = g^[(F s).length] s := by
  apply runLoop_eq_iterate
  intro i hi
  have h₁ := length_iterate_le_of_growth hc hg (i + 1) s
  have h₂ : (i + 1) * c s ≤ (F s).length * c s := Nat.mul_le_mul_right _ hi
  omega

/-- **Quadratic bound.** The bit string of $8(|s| + 1)^2$ zeros, used as the bound of loops with
bounded growth. -/
def sqB (s : List Bool) : List Bool := List.replicate (8 * (s.length + 1) ^ 2) false

/-- **The quadratic bound is polynomial-time.** -/
theorem polySqB : IsPolyTime sqB := by
  have e : sqB = fun x => List.replicate
      ((Polynomial.C 8 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval x.length) false := by
    funext x
    simp [sqB]
  rw [e]
  exact polySize _

/-- **Room in the quadratic bound.** If $f \le |s|$ and $c \le 7|s| + 7$, then $|s| + f c$ is at
most the length of `sqB s`. -/
theorem le_sqB {s : List Bool} {f c : ℕ} (hf : f ≤ s.length) (hc : c ≤ 7 * s.length + 7) :
    s.length + f * c ≤ (sqB s).length := by
  simp only [sqB, List.length_replicate]
  nlinarith

/-! ### Counting true bits -/

/-- **True bits.** One true bit for each true bit of $u$. -/
def countTrue : List Bool → List Bool :=
  scan (fun (_ : Unit) (b : Bool) => ((), if b then [true] else [])) (fun _ => []) ()

/-- **Length of the true bits.** `countTrue u` has as many bits as $u$ has true bits. -/
theorem length_countTrue (u : List Bool) : (countTrue u).length = u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    unfold countTrue at ih ⊢
    cases b <;> simp [scan, ih]

/-- **Counting true bits is polynomial-time.** -/
theorem polyCountTrue : IsPolyTime countTrue := polyScan _ _ _

/-! ### Binary logarithm of a length -/

/-- **Bit length.** $\lfloor \log_2 m \rfloor + 1$ for $m \ge 1$, and $0$ for $m = 0$. -/
def logLen (m : ℕ) : ℕ := if m = 0 then 0 else Nat.log 2 m + 1

private theorem lt_two_pow_iff_logLen_le (m j : ℕ) : m < 2 ^ j ↔ logLen m ≤ j := by
  unfold logLen
  split_ifs with hm
  · subst hm
    exact ⟨fun _ => Nat.zero_le _, fun _ => by positivity⟩
  · rw [← Nat.log_lt_iff_lt_pow (by norm_num) hm]
    omega

private theorem logLen_le (m : ℕ) : logLen m ≤ m := by
  unfold logLen
  split_ifs with hm
  · omega
  · have := Nat.log_lt_self 2 hm
    omega

/-- **Halving.** The bits of $u$ at odd positions (counting from $0$): a string of length
$\lfloor |u| / 2 \rfloor$. -/
def halve : List Bool → List Bool :=
  scan (fun (q : Bool) (b : Bool) => (!q, if q then [b] else [])) (fun _ => []) false

private theorem length_scan_halve (q : Bool) (u : List Bool) :
    (scan (fun (q : Bool) (b : Bool) => (!q, if q then [b] else [])) (fun _ => []) q u).length =
      (u.length + if q then 1 else 0) / 2 := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons b u ih =>
    cases q <;> simp [scan, ih]
    omega

private theorem length_halve (u : List Bool) : (halve u).length = u.length / 2 := by
  unfold halve
  simpa using length_scan_halve false u

private theorem length_halve_iterate (u : List Bool) :
    ∀ j : ℕ, (halve^[j] u).length = u.length / 2 ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', length_halve, ih, Nat.div_div_eq_div_mul, pow_succ]

/-- **Halving step.** One halving step on the record `(value, count)`, idle once the value is
empty. -/
def logStep (s : List Bool) : List Bool :=
  if (fld 0 s).isEmpty then s else pk [halve (fld 0 s), fld 1 s ++ [true]]

/-- **Bit length of a length, in unary.** A string of length $\lfloor \log_2 |y| \rfloor + 1$, or
the empty string when $y$ is empty. -/
def logCount (y : List Bool) : List Bool :=
  fld 1 (runLoop logStep (fld 0) sqB (pk [y, []]))

private theorem logStep_iter (y c : List Bool) : ∀ i : ℕ,
    logStep^[i] (pk [y, c]) = pk [halve^[min i (logLen y.length)] y,
      c ++ List.replicate (min i (logLen y.length)) true] := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hi : i < logLen y.length
    · have hne : halve^[i] y ≠ [] := by
        intro h
        have h₁ := congrArg List.length h
        rw [length_halve_iterate, List.length_nil, Nat.div_eq_zero_iff] at h₁
        have := (lt_two_pow_iff_logLen_le y.length i).not.mpr (by omega)
        have : 0 < 2 ^ i := by positivity
        omega
      rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ logLen y.length)]
      simp [logStep, hne, Function.iterate_succ_apply', List.replicate_succ']
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      have he : halve^[logLen y.length] y = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [length_halve_iterate]
        exact Nat.div_eq_of_lt ((lt_two_pow_iff_logLen_le y.length _).mpr le_rfl)
      simp [logStep, he]

private theorem polyLogStep : IsPolyTime logStep :=
  polyIte (polyEmpty (polyFld 0)) polyId
    (polyPk2 ((polyFld 0).comp (polyScan _ _ _)) (polyAppend (polyFld 1) (polyConst [true])))

/-- **The unary bit length is polynomial-time.** If $f$ is polynomial-time, so is $s \mapsto$
`logCount (f s)`. -/
theorem polyLogCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => logCount (f s) :=
  (polyPk2 hf (polyConst [])).comp ((polyRunLoop polyLogStep (polyFld 0) polySqB).comp (polyFld 1))

private theorem length_logStep (s : List Bool) : (logStep s).length ≤ s.length + 4 := by
  unfold logStep
  split_ifs
  · omega
  · have := sum_fld_le 2 s
    have := length_halve (fld 0 s)
    simp [List.range_succ, length_pk] at *
    omega

/-- **Length of the unary bit length.** `logCount y` has length `logLen |y|`. -/
theorem length_logCount (y : List Bool) : (logCount y).length = logLen y.length := by
  unfold logCount
  rw [runLoop_eq_of_growth (c := fun _ => 4) (fun _ => le_rfl) length_logStep]
  · simp only [fld_pk]
    simp [logStep_iter, min_eq_right (logLen_le y.length)]
  · apply le_sqB
    · simp [length_pk]; omega
    · omega

/-! ### Unary products, powers and multiples -/

/-- **Unary multiplication step.** One step of unary multiplication on the record
`(counter, multiplicand, product)`. -/
def mulStep (s : List Bool) : List Bool := pk [(fld 0 s).tail, fld 1 s, fld 2 s ++ fld 1 s]

/-- **Unary product.** A string of length $|u| \cdot |v|$: $|u|$ copies of $v$. -/
def mulU (u v : List Bool) : List Bool := fld 2 (runLoop mulStep (fld 0) sqB (pk [u, v, []]))

private theorem mulStep_iter (v : List Bool) : ∀ (u acc : List Bool),
    mulStep^[u.length] (pk [u, v, acc]) = pk [[], v, acc ++ (List.replicate u.length v).flatten]
  | [], acc => by simp
  | b :: u, acc => by
    have h : mulStep (pk [b :: u, v, acc]) = pk [u, v, acc ++ v] := by simp [mulStep]
    rw [List.length_cons, Function.iterate_succ_apply, h, mulStep_iter v u (acc ++ v)]
    simp [List.replicate_succ, List.append_assoc]

private theorem polyMulStep : IsPolyTime mulStep :=
  polyPk3 ((polyFld 0).comp polyTail) (polyFld 1) (polyAppend (polyFld 2) (polyFld 1))

/-- **Unary products are polynomial-time.** If $f$ and $g$ are polynomial-time, so is $s \mapsto$
`mulU (f s) (g s)`. -/
theorem polyMulU {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => mulU (f s) (g s) :=
  (polyPk3 hf hg (polyConst [])).comp
    ((polyRunLoop polyMulStep (polyFld 0) polySqB).comp (polyFld 2))

/-- **Length of a unary product.** `mulU u v` has length $|u| \cdot |v|$. -/
theorem length_mulU (u v : List Bool) : (mulU u v).length = u.length * v.length := by
  unfold mulU
  rw [runLoop_eq_of_growth (c := fun s => 3 + 2 * (fld 1 s).length)]
  · simp only [fld_pk]
    simp [mulStep_iter]
  · intro s; simp [mulStep]
  · intro s
    have := sum_fld_le 3 s
    simp [List.range_succ, length_pk, mulStep] at *
    omega
  · apply le_sqB
    · simp [length_pk]; omega
    · simp [length_pk]; omega

/-- **Unary power.** `powU e u` has length $|u|^e$. -/
def powU : ℕ → List Bool → List Bool
  | 0, _ => [true]
  | e + 1, u => mulU u (powU e u)

/-- **Length of a unary power.** `powU e u` has length $|u|^e$. -/
theorem length_powU (e : ℕ) (u : List Bool) : (powU e u).length = u.length ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [powU, length_mulU, ih, pow_succ, Nat.mul_comm]

/-- **Unary powers are polynomial-time.** For a fixed exponent $e$ and polynomial-time $f$, the map
$s \mapsto$ `powU e (f s)` is polynomial-time. -/
theorem polyPowU (e : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => powU e (f s) := by
  induction e with
  | zero => exact polyConst [true]
  | succ e ih => exact polyMulU hf ih

/-- **Unary multiple.** `repU c u` is $c$ copies of $u$, of length $c \cdot |u|$. -/
def repU : ℕ → List Bool → List Bool
  | 0, _ => []
  | c + 1, u => u ++ repU c u

/-- **Length of a unary multiple.** `repU c u` has length $c \cdot |u|$. -/
theorem length_repU (c : ℕ) (u : List Bool) : (repU c u).length = c * u.length := by
  induction c with
  | zero => simp [repU]
  | succ c ih => simp [repU, ih, Nat.succ_mul, Nat.add_comm]

/-- **Unary multiples are polynomial-time.** For a fixed $c$ and polynomial-time $f$, the map
$s \mapsto$ `repU c (f s)` is polynomial-time. -/
theorem polyRepU (c : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => repU c (f s) := by
  induction c with
  | zero => exact polyConst []
  | succ c ih => exact polyAppend hf ih

/-! ### Lockstep maps over two strings -/

/-- **Lockstep step.** One lockstep step on the record `(u, v, output)`. -/
def zipStep (op : Bool → Bool → List Bool) (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, (fld 1 s).tail,
    fld 2 s ++ op ((fld 0 s).headD false) ((fld 1 s).headD false)]

/-- **Lockstep map.** The concatenation of $\mathrm{op}(u_i, v_i)$ for $i < |u|$, reading both
strings in lockstep. -/
def zipL (op : Bool → Bool → List Bool) (u v : List Bool) : List Bool :=
  fld 2 (runLoop (zipStep op) (fld 0) sqB (pk [u, v, []]))

private theorem zipStep_iter (op : Bool → Bool → List Bool) : ∀ (u v acc : List Bool),
    u.length ≤ v.length → (zipStep op)^[u.length] (pk [u, v, acc]) =
      pk [[], v.drop u.length, acc ++ (List.zipWith op u v).flatten]
  | [], v, acc, _ => by simp
  | a :: u, [], acc, h => by simp at h
  | a :: u, b :: v, acc, h => by
    have e : zipStep op (pk [a :: u, b :: v, acc]) = pk [u, v, acc ++ op a b] := by
      simp [zipStep]
    simp only [List.length_cons] at h
    rw [List.length_cons, Function.iterate_succ_apply, e, zipStep_iter op u v _ (by omega)]
    simp [List.append_assoc]

private theorem polyZipStep (op : Bool → Bool → List Bool) : IsPolyTime (zipStep op) :=
  polyPk3 ((polyFld 0).comp polyTail) ((polyFld 1).comp polyTail)
    (polyAppend (polyFld 2) (polyOp2 (polyHead (polyFld 0)) (polyHead (polyFld 1)) op))

/-- **Lockstep maps are polynomial-time.** If $f$ and $g$ are polynomial-time, so is $s \mapsto$
`zipL op (f s) (g s)`. -/
theorem polyZipL (op : Bool → Bool → List Bool) {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => zipL op (f s) (g s) :=
  (polyPk3 hf hg (polyConst [])).comp
    ((polyRunLoop (polyZipStep op) (polyFld 0) polySqB).comp (polyFld 2))

/-- **The lockstep map.** If every value of `op` has at most one bit and $|u| \le |v|$, then
`zipL op u v` is the concatenation of $\mathrm{op}(u_i, v_i)$ for $i < |u|$. -/
theorem zipL_eq (op : Bool → Bool → List Bool) (hop : ∀ a b, (op a b).length ≤ 1)
    (u v : List Bool) (h : u.length ≤ v.length) : zipL op u v = (List.zipWith op u v).flatten := by
  unfold zipL
  rw [runLoop_eq_of_growth (c := fun _ => 5) (fun _ => le_rfl)]
  · simp only [fld_pk]
    simp [zipStep_iter op u v [] h]
  · intro s
    have := sum_fld_le 3 s
    have := hop ((fld 0 s).headD false) ((fld 1 s).headD false)
    simp [List.range_succ, length_pk, zipStep] at *
    omega
  · apply le_sqB
    · simp [length_pk]; omega
    · omega

/-! ### Binary increment -/

/-- **Binary increment.** Add one to a counter written least significant bit first, keeping its
width (the carry out of the top bit is dropped). -/
def inc : List Bool → List Bool :=
  scan (fun (c : Bool) (b : Bool) => (b && c, [xor b c])) (fun _ => []) true

/-- **Binary increment is polynomial-time.** -/
theorem polyInc : IsPolyTime inc := polyScan _ _ _

private theorem scan_inc_false (u : List Bool) :
    scan (fun (c : Bool) (b : Bool) => (b && c, [xor b c])) (fun _ => []) false u = u := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [scan, ih]

/-- **Binary increment keeps the length.** -/
theorem length_inc (u : List Bool) : (inc u).length = u.length := by
  suffices h : ∀ c : Bool, (scan (fun (c : Bool) (b : Bool) => (b && c, [xor b c]))
      (fun _ => []) c u).length = u.length from h true
  induction u with
  | nil => intro c; rfl
  | cons b u ih => intro c; simp [scan, ih]

/-- **Binary increment of low bits.** Incrementing the $d$ low bits of $k$ gives the $d$ low bits of
$k + 1$. -/
theorem inc_natBits (d : ℕ) : ∀ k : ℕ, inc (natBits d k) = natBits d (k + 1) := by
  induction d with
  | zero => intro k; rfl
  | succ d ih =>
    intro k
    rw [natBits_succ_len, natBits_succ_len]
    have h0 : ∀ m : ℕ, m.testBit 0 = decide (m % 2 = 1) := fun m => Nat.testBit_zero m
    rw [h0, h0]
    by_cases hk : k % 2 = 1
    · have e : (k + 1) / 2 = k / 2 + 1 := by omega
      have := ih (k / 2)
      unfold inc at this ⊢
      simp [scan, hk, e, this, show ¬ (k + 1) % 2 = 1 by omega]
    · have e : (k + 1) / 2 = k / 2 := by omega
      unfold inc
      simp [scan, hk, e, scan_inc_false, show (k + 1) % 2 = 1 by omega]

/-! ### Table lookup -/

/-- **Entries of one parity.** The entries of $t$ at the positions $j$ with $j \equiv b \pmod 2$,
in order. -/
def selPar (b : Bool) : List Bool → List Bool :=
  scan (fun (q : Bool) (x : Bool) => (!q, if q then [x] else [])) (fun _ => []) (!b)

private theorem getD_scan_par (q : Bool) : ∀ (t : List Bool) (j : ℕ),
    (scan (fun (q : Bool) (x : Bool) => (!q, if q then [x] else [])) (fun _ => []) q t).getD j
      false = t.getD ((if q then 0 else 1) + 2 * j) false := by
  intro t
  induction t generalizing q with
  | nil => intro j; cases q <;> simp [scan]
  | cons x t ih =>
    intro j
    cases q with
    | false =>
      simp only [scan, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [ih true j]
      simp [show 1 + 2 * j = (2 * j) + 1 by omega]
    | true =>
      simp only [scan, Bool.not_true, ↓reduceIte, List.cons_append, List.nil_append]
      cases j with
      | zero => simp
      | succ j =>
        rw [List.getD_cons_succ, ih false j]
        simp [show 2 * (j + 1) = (1 + 2 * j) + 1 by omega]

private theorem getD_selPar (b : Bool) (t : List Bool) (j : ℕ) :
    (selPar b t).getD j false = t.getD ((if b then 1 else 0) + 2 * j) false := by
  unfold selPar
  rw [getD_scan_par]
  cases b <;> rfl

private theorem length_selPar_le (b : Bool) (t : List Bool) : (selPar b t).length ≤ t.length := by
  unfold selPar
  rw [length_scan_halve]
  split_ifs <;> omega

/-- **Table lookup step.** One lookup step on the record `(index bits, table)`. -/
def lookupStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, selPar ((fld 0 s).headD false) (fld 1 s)]

/-- **Table lookup.** Entry $\sum_j b_j 2^j$ of the table $t$, for the index bits
$b = (b_0, b_1, \dots)$, least significant first; false when $t$ has no such entry. -/
def lookupB (bs t : List Bool) : Bool :=
  (fld 1 (runLoop lookupStep (fld 0) sqB (pk [bs, t]))).headD false

private theorem lookupStep_iter : ∀ (bs t : List Bool),
    (fld 1 (lookupStep^[bs.length] (pk [bs, t]))).headD false = t.getD (bitsToNat bs) false
  | [], t => by cases t <;> simp [bitsToNat]
  | b :: bs, t => by
    have e : lookupStep (pk [b :: bs, t]) = pk [bs, selPar b t] := by simp [lookupStep]
    rw [List.length_cons, Function.iterate_succ_apply, e, lookupStep_iter bs (selPar b t),
      getD_selPar]
    simp [bitsToNat]

private theorem polySelPar {a : List Bool → Bool} {f : List Bool → List Bool} (ha : IsPolyTime a)
    (hf : IsPolyTime f) : IsPolyTime fun s => selPar (a s) (f s) := by
  have e : (fun s => selPar (a s) (f s)) =
      fun s => if a s then selPar true (f s) else selPar false (f s) := by
    funext s
    cases a s <;> rfl
  rw [e]
  exact polyIte ha (hf.comp (polyScan _ _ _)) (hf.comp (polyScan _ _ _))

private theorem polyLookupStep : IsPolyTime lookupStep :=
  polyPk2 ((polyFld 0).comp polyTail) (polySelPar (polyHead (polyFld 0)) (polyFld 1))

/-- **Table lookup is polynomial-time.** If $f$ and $g$ are polynomial-time, so is $s \mapsto$
`lookupB (f s) (g s)`. -/
theorem polyLookupB {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => lookupB (f s) (g s) :=
  polyHead ((polyPk2 hf hg).comp
    ((polyRunLoop polyLookupStep (polyFld 0) polySqB).comp (polyFld 1)))

/-- **Table lookup.** `lookupB bs t` is entry `bitsToNat bs` of $t$, or false when there is no such
entry. -/
theorem lookupB_eq (bs t : List Bool) : lookupB bs t = t.getD (bitsToNat bs) false := by
  unfold lookupB
  rw [runLoop_eq_of_growth (c := fun _ => 2) (fun _ => le_rfl)]
  · simpa using lookupStep_iter bs t
  · intro s
    have := sum_fld_le 2 s
    have := length_selPar_le ((fld 0 s).headD false) (fld 1 s)
    simp [List.range_succ, length_pk, lookupStep] at *
    omega
  · apply le_sqB
    · simp [length_pk]; omega
    · omega

/-! ### Taking records -/

/-- **Frame-taking step.** One step on the record `(counter, remaining records, output)`. -/
def takeStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, afterFrame (fld 1 s),
    if (fld 1 s).isEmpty then fld 2 s else fld 2 s ++ delimit (firstFrame (fld 1 s))]

/-- **First records.** The record of the first $|c|$ entries of a record `pk ms`. -/
def takeFrames (c L : List Bool) : List Bool :=
  fld 2 (runLoop takeStep (fld 0) sqB (pk [c, L, []]))

private theorem takeStep_iter : ∀ (c : List Bool) (ms : List (List Bool)) (acc : List Bool),
    takeStep^[c.length] (pk [c, pk ms, acc]) =
      pk [[], pk (ms.drop c.length), acc ++ pk (ms.take c.length)]
  | [], ms, acc => by simp
  | x :: c, [], acc => by
    have e : takeStep (pk [x :: c, pk [], acc]) = pk [c, pk [], acc] := by simp [takeStep]
    rw [List.length_cons, Function.iterate_succ_apply, e, takeStep_iter c [] acc]
    simp
  | x :: c, m :: ms, acc => by
    have e : takeStep (pk [x :: c, pk (m :: ms), acc]) = pk [c, pk ms, acc ++ delimit m] := by
      simp only [takeStep, fld_pk, List.getD_cons_zero, List.getD_cons_succ]
      have hm : delimit m ≠ [] := by cases m <;> simp [delimit]
      simp [pk_cons, hm]
    rw [List.length_cons, Function.iterate_succ_apply, e, takeStep_iter c ms]
    simp [pk_cons, List.append_assoc]

private theorem polyTakeStep : IsPolyTime takeStep :=
  polyPk3 ((polyFld 0).comp polyTail) ((polyFld 1).comp polyAfterFrame)
    (polyIte (polyEmpty (polyFld 1)) (polyFld 2)
      (polyPack' (polyFld 2) ((polyFld 1).comp polyFirstFrame)))
where
  polyPack' {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun s => f s ++ delimit (g s) := polyAppend hf (hg.comp polyDelimit)

/-- **Taking first records is polynomial-time.** If $f$ and $g$ are polynomial-time, so is
$s \mapsto$ `takeFrames (f s) (g s)`. -/
theorem polyTakeFrames {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => takeFrames (f s) (g s) :=
  (polyPk3 hf hg (polyConst [])).comp
    ((polyRunLoop polyTakeStep (polyFld 0) polySqB).comp (polyFld 2))

/-- **First records.** `takeFrames c` sends the record of $ms$ to the record of the first $|c|$
entries of $ms$. -/
theorem takeFrames_eq (c : List Bool) (ms : List (List Bool)) :
    takeFrames c (pk ms) = pk (ms.take c.length) := by
  unfold takeFrames
  rw [runLoop_eq_of_growth (c := fun s => 5 + 4 * (fld 1 s).length)]
  · simp only [fld_pk]
    simp [takeStep_iter c ms []]
  · intro s
    have := length_afterFrame_le (fld 1 s)
    simp [takeStep]
    omega
  · intro s
    have := sum_fld_le 3 s
    have := length_frames (fld 1 s)
    simp only [takeStep]
    split_ifs <;> simp [List.range_succ, length_pk] at * <;> omega
  · apply le_sqB
    · simp [length_pk]; omega
    · simp [length_pk]; omega

/-! ### Powers of two with a pad -/

/-- **Doubling step.** One doubling step on the record `(counter, value, pad)`. -/
def dblStep (s : List Bool) : List Bool := pk [(fld 0 s).tail, fld 1 s ++ fld 1 s, fld 2 s]

/-- **Unary power of two.** A string of length $2^{|k|}$, provided the pad $P$ has length at least
$2 \cdot 2^{|k|}$: the loop doubles a one-bit string $|k|$ times, its values bounded by the pad. -/
def pow2U (k P : List Bool) : List Bool :=
  fld 1 (runLoop dblStep (fld 0) (fun s => s ++ fld 2 s) (pk [k, [true], P]))

private theorem dblStep_iter (k P : List Bool) : ∀ i : ℕ,
    dblStep^[i] (pk [k, [true], P]) = pk [k.drop i, List.replicate (2 ^ i) true, P] := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [dblStep, List.tail_drop, pow_succ, Nat.mul_two]

private theorem polyDblStep : IsPolyTime dblStep :=
  polyPk3 ((polyFld 0).comp polyTail) (polyAppend (polyFld 1) (polyFld 1)) (polyFld 2)

/-- **Unary powers of two are polynomial-time.** If $f$ and $g$ are polynomial-time, so is
$s \mapsto$ `pow2U (f s) (g s)`. -/
theorem polyPow2U {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => pow2U (f s) (g s) :=
  (polyPk3 hf (polyConst [true]) hg).comp
    ((polyRunLoop polyDblStep (polyFld 0) (polyAppend polyId (polyFld 2))).comp (polyFld 1))

/-- **Length of a unary power of two.** If $2 \cdot 2^{|k|} \le |P|$, then `pow2U k P` has length
$2^{|k|}$. -/
theorem length_pow2U (k P : List Bool) (hP : 2 * 2 ^ k.length ≤ P.length) :
    (pow2U k P).length = 2 ^ k.length := by
  unfold pow2U
  rw [runLoop_eq_iterate]
  · simp [dblStep_iter]
  · intro i hi
    simp only [fld_pk, List.getD_cons_zero, List.getD_cons_succ] at hi ⊢
    rw [dblStep_iter]
    have h₁ : 2 ^ (i + 1) ≤ 2 ^ k.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [length_pk]
    omega

/-- **Scaled quadratic bound.** The bit string of $k(|s| + 1)^2$ zeros. -/
def sqBk (k : ℕ) (s : List Bool) : List Bool := List.replicate (k * (s.length + 1) ^ 2) false

/-- **The scaled quadratic bound is polynomial-time.** For every $k$, `sqBk k` is polynomial-time.
-/
theorem polySqBk (k : ℕ) : IsPolyTime (sqBk k) := by
  have e : sqBk k = fun x => List.replicate
      ((Polynomial.C k * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval x.length) false := by
    funext x
    simp [sqBk]
  rw [e]
  exact polySize _

/-- **Room in the scaled quadratic bound.** If $f \le |s|$ and $c + 1 \le k(|s| + 1)$, then
$|s| + f c$ is at most the length of `sqBk k s`. -/
theorem le_sqBk {k : ℕ} {s : List Bool} {f c : ℕ} (hf : f ≤ s.length)
    (hc : c + 1 ≤ k * (s.length + 1)) : s.length + f * c ≤ (sqBk k s).length := by
  simp only [sqBk, List.length_replicate]
  have h₁ : f * c ≤ s.length * c := Nat.mul_le_mul_right c hf
  have h₂ : s.length * (c + 1) ≤ s.length * (k * (s.length + 1)) := Nat.mul_le_mul_left _ hc
  nlinarith

/-- **Fields are no longer than the record.** Every field of $s$ is at most as long as $s$. -/
theorem length_fld_le (i : ℕ) (s : List Bool) : (fld i s).length ≤ s.length := by
  induction i generalizing s with
  | zero => have := length_frames s; rw [fld_zero]; omega
  | succ i ih =>
    rw [fld_succ]
    exact (ih _).trans (length_afterFrame_le s)

/-- **Length of a guarded loop.** The guarded loop `runLoop g F B s` is at most as long as the
longer of $B(s)$ and $s$. -/
theorem length_runLoop_le (g F B : List Bool → List Bool) (s : List Bool) :
    (runLoop g F B s).length ≤ max (B s).length s.length :=
  length_guardStep_iterate g (B s) _ s

private theorem repU_append_comm (i : ℕ) (u : List Bool) : repU i u ++ u = u ++ repU i u := by
  induction i with
  | zero => simp [repU]
  | succ i ih =>
    rw [show repU (i + 1) u = u ++ repU i u from rfl, List.append_assoc, ih]

/-- **Unary multiple, appending.** $c + 1$ copies of $u$ are $c$ copies of $u$ followed by $u$. -/
theorem repU_succ' (i : ℕ) (u : List Bool) : repU (i + 1) u = repU i u ++ u :=
  (repU_append_comm i u).symm

/-- **Zeros.** One false bit for each bit of $u$. -/
def zeros : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()

/-- **Zeros.** `zeros u` is the list of $|u|$ false bits. -/
theorem zeros_eq (u : List Bool) : zeros u = List.replicate u.length false := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    unfold zeros at ih ⊢
    simp [scan, ih, List.replicate_succ]

/-- **Zeros are polynomial-time.** -/
theorem polyZeros : IsPolyTime zeros := polyScan _ _ _

private theorem length_pk2_le (s a b : List Bool) : (pk [a, b]).length ≤
    s.length + 2 + 2 * ((a.length - (fld 0 s).length) + (b.length - (fld 1 s).length)) := by
  have h := sum_fld_le 2 s
  rw [show List.range 2 = [0, 1] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [length_pk]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem length_pk3_le (s a b c : List Bool) : (pk [a, b, c]).length ≤
    s.length + 3 + 2 * ((a.length - (fld 0 s).length) + (b.length - (fld 1 s).length) +
      (c.length - (fld 2 s).length)) := by
  have h := sum_fld_le 3 s
  rw [show List.range 3 = [0, 1, 2] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [length_pk]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Length of a rebuilt four-field record.** The record of $a, b, c, e$ has length at most
$|s| + 4$ plus twice the total amount by which $a, b, c, e$ are longer than fields $0, \dots, 3$ of
$s$. -/
theorem length_pk4_le (s a b c e : List Bool) : (pk [a, b, c, e]).length ≤
    s.length + 4 + 2 * ((a.length - (fld 0 s).length) + (b.length - (fld 1 s).length) +
      (c.length - (fld 2 s).length) + (e.length - (fld 3 s).length)) := by
  have h := sum_fld_le 4 s
  rw [show List.range 4 = [0, 1, 2, 3] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [length_pk]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Length of a rebuilt five-field record.** The record of $a, b, c, e, f$ has length at most
$|s| + 5$ plus twice the total amount by which $a, b, c, e, f$ are longer than fields $0, \dots, 4$
of $s$. -/
theorem length_pk5_le (s a b c e f : List Bool) : (pk [a, b, c, e, f]).length ≤
    s.length + 5 + 2 * ((a.length - (fld 0 s).length) + (b.length - (fld 1 s).length) +
      (c.length - (fld 2 s).length) + (e.length - (fld 3 s).length) +
      (f.length - (fld 4 s).length)) := by
  have h := sum_fld_le 5 s
  rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [length_pk]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end Cslib.Complexity.NisanWigderson.SeedList
