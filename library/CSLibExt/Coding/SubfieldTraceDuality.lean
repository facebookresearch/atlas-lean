/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Duality between subfield subcodes and trace codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(1), p. 263. For finite fields the exercise
asks to identify the dual of the subfield subcode with the trace of the dual. Here that
equality is proved for any finite separable extension of fields.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Matrix

variable (K : Type*) {L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- **Subfield subcode.** A word over $K$ belongs to the subfield subcode of $C$ over $L$
when its coordinatewise image under $K\to L$ lies in $C$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(1), p. 263, for finite fields; this definition
also applies to a general field extension. -/
@[expose] def subfieldSubcode (C : LinearCode L ι) : LinearCode K ι :=
  (C.restrictScalars K).comap ((Algebra.linearMap K L).compLeft ι)

/-- **Trace code.** The trace code consists of the words obtained by applying
$\operatorname{Tr}_{L/K}$ at every coordinate of a single word of $C$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(1), p. 263, for the coordinatewise trace over
finite fields. -/
@[expose] noncomputable def traceCode (C : LinearCode L ι) : LinearCode K ι :=
  (C.restrictScalars K).map ((Algebra.trace K L).compLeft ι)

variable [Fintype ι]

private theorem trace_dot (x : ι → K) (v : ι → L) :
    Algebra.trace K L ((algebraMap K L ∘ x) ⬝ᵥ v) = x ⬝ᵥ (Algebra.trace K L ∘ v) := by
  simp only [dotProduct, map_sum, Function.comp_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem dual_traceCode [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (C : LinearCode L ι) : dual (traceCode K C) = subfieldSubcode K (dual C) := by
  ext x
  rw [mem_dual]
  change (∀ w ∈ traceCode K C, x ⬝ᵥ w = 0) ↔ (algebraMap K L ∘ x) ∈ dual C
  rw [mem_dual]
  constructor
  · intro hx v hv
    apply (traceForm_nondegenerate K L).1
    intro a
    have h := hx (Algebra.trace K L ∘ (a • v)) ⟨a • v, C.smul_mem a hv, rfl⟩
    rw [← trace_dot, dotProduct_smul, smul_eq_mul] at h
    simpa only [Algebra.traceForm_apply, mul_comm _ a] using h
  · intro hx w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    change x ⬝ᵥ (Algebra.trace K L ∘ v) = 0
    rw [← trace_dot, hx v hv, map_zero]

/-- **Delsarte's trace duality.** For a finite separable field extension $L/K$ and an
$L$-linear code $C$, the $K$-dual of its subfield subcode is exactly the coordinatewise trace
image of its $L$-dual.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(1), p. 263, for finite fields; the identity here
applies to all finite separable extensions. -/
theorem dual_subfieldSubcode [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (C : LinearCode L ι) : dual (subfieldSubcode K C) = traceCode K (dual C) := by
  rw [← dual_dual (traceCode K (dual C)), dual_traceCode, dual_dual]

end Cslib.CodingTheory.LinearCode
