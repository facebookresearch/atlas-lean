/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stride polynomial triples over a finite field

`StrideCodes.member` describes the polynomial, width, and stride. `StrideCodes.code` represents
all three entries by polynomials.
-/

open Polynomial

@[expose] public section

namespace StrideCodes

/-- Over a finite field $K$ of order $q$, a polynomial $F$ has width $w$ and stride $s$ if
$0 \le w \le s$, $s = q^\ell$ for some $\ell \in \mathbb N$, and for some $d \in \mathbb N$
there are coefficients $a_{ij} \in K$ with $F = \sum_{i<d}\sum_{j<w} a_{ij}X^{si+j}$.
Both $d$ and $w$ may be zero. An empty sum is zero. -/
def member {K : Type*} [Field K] [Finite K] (F : K[X]) (w s : ℕ) : Prop :=
  letI := Fintype.ofFinite K
  w ≤ s ∧ (∃ l : ℕ, s = Fintype.card K ^ l) ∧
    ∃ d : ℕ, ∃ a : Fin d → Fin w → K, F = ∑ i, ∑ j, C (a i j) * X ^ (s * i.val + j.val)

/-- **Stride polynomial triples.** For a finite field $K$, the coded set consists of the triples
$(F,X^w,X^s)$ in $K[X]^3$ for which $F$ has width $w$ and stride $s$ in the sense of
`StrideCodes.member`. The natural number $0$ is coded by $1$.

Source: Jeroen Demeyer, *Recursively enumerable sets of polynomials over a finite field are
Diophantine*, Inventiones Mathematicae 170 (2007), 655–670, doi:10.1007/s00222-007-0078-6,
Section 3, Definition 2 and equation (1), pp. 657–658 (not read; unverified) -/
def code (K : Type*) [Field K] [Finite K] : Set (K[X] × K[X] × K[X]) :=
  {p | ∃ w s : ℕ, member p.1 w s ∧ p.2.1 = X ^ w ∧ p.2.2 = X ^ s}

variable {K : Type*} [Field K] [Finite K]

/-- For a finite field $K$, the coded triple belongs to `code K` exactly when the original
triple satisfies `member`. The natural coordinates are recovered by `Polynomial.natDegree_X_pow`. -/
theorem rules (F : K[X]) (w s : ℕ) : (F, X ^ w, X ^ s) ∈ code K ↔ member F w s := by
  have h : Function.LeftInverse natDegree (fun n : ℕ => (X : K[X]) ^ n) := natDegree_X_pow
  constructor
  · rintro ⟨a, b, hm, ha, hb⟩
    have hw : w = a := h.injective ha
    have hs : s = b := h.injective hb
    rwa [hw, hs]
  · exact fun hm => ⟨w, s, hm, rfl, rfl⟩

/-- Over a finite field of order $q$, the zero polynomial admits every width $w \le q^\ell$
at stride $q^\ell$, using the empty outer sum (`Fintype.sum_empty`). -/
theorem zero_member (w l : ℕ) (hw : w ≤ Nat.card K ^ l) :
    member (0 : K[X]) w (Nat.card K ^ l) :=
  ⟨hw, ⟨l, by rw [Fintype.card_eq_nat_card]⟩, 0, fun _ _ => 0, by simp⟩

/-- Over a finite field of order $q$, width zero permits exactly the zero polynomial at
strides $q^\ell$ for $\ell \in \mathbb N$, since all inner sums are empty (`Fintype.sum_empty`). -/
theorem member_zero_width_iff (F : K[X]) (s : ℕ) :
    member F 0 s ↔ F = 0 ∧ ∃ l : ℕ, s = Nat.card K ^ l := by
  constructor
  · rintro ⟨_, hs, d, a, hF⟩
    exact ⟨by simpa using hF, by simpa only [Fintype.card_eq_nat_card] using hs⟩
  · rintro ⟨rfl, l, rfl⟩
    exact zero_member 0 l (Nat.zero_le _)

end StrideCodes
