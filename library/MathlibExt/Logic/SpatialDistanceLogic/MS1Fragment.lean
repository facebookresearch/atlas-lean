/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.SpatialDistanceLogic
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# The fragment MS₁ of MS with natural-number parameters

The terms of the fragment $\mathcal{MS}_1[\mathbb N]$ of the logic MS of distance spaces are built
from the variables by complement, intersection and the operators $\exists^{\le b}_{> 0}$ for
natural numbers $b \ge 1$, and its formulas are built from inclusions between such terms by
negation and conjunction.

## Implementation notes

The fragment is carved out of `SpatialDistanceLogic.Term` and `SpatialDistanceLogic.Formula` by
the inductive predicates `Term.IsMS₁Nat` and `Formula.IsMS₁Nat`, so its terms and formulas keep the
denotation `Term.denote` and the truth relation `Formula.Holds` of MS. The union `Term.union` and
the operator `Term.somewhereWithin` are abbreviations by complement and intersection: the term
`somewhereWithin b hb s` is the union of `somewhere (.annulus 0 b hb) s`, whose test $0 < r < b$
on the distance $r$ needs the proof `hb` of $0 < b$, and `somewhere (.exact b) s`. The parameter $b$
of the fragment is at least $1$ because $\exists^{< b}_{> 0}$ needs $0 < b$; a natural number
$b \ge 1$ enters through its cast to `ℚ≥0`.

In a model on a distance space $(W, d)$, a point $x \in W$ lies in the denotation of
$\exists^{\le b}_{> 0} s$ exactly when some point $y$ in the denotation of $s$ has
$0 < d(x, y) \le b$; test 1 checks this.

## References

* [O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric
  Spaces*][kutz2003metric] (not read; unverified)
-/

@[expose] public section

namespace SpatialDistanceLogic

universe u v

namespace Term

variable {V : Type u} {N : Type v}

/-- **Union of terms.** The union of terms $s$ and $t$ is $s \sqcup t = \neg(\neg s \sqcap \neg t)$,
where $\neg$ is complement and $\sqcap$ is intersection.

Source: [O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric
Spaces* (§2.2, p. 267) (not read; unverified)][kutz2003metric]. -/
def union (s t : Term V N) : Term V N :=
  compl (inter (compl s) (compl t))

/-- **The operator $\exists^{\le b}_{> 0}$.** For a positive rational number $b$ and a term $s$,
$\exists^{\le b}_{> 0} s = \exists^{< b}_{> 0} s \sqcup \exists^{= b} s$: the union of the term
that asks for a point of $s$ at a distance $r$ with $0 < r < b$, which needs $0 < b$, and the term
that asks for a point of $s$ at distance exactly $b$. The fragment $\mathcal{MS}_1[\mathbb N]$ takes
$b$ to be a natural number with $b \ge 1$; the definition needs only $b > 0$.

Source: [O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric
Spaces* (§2.2, p. 268) (not read; unverified)][kutz2003metric]. -/
def somewhereWithin (b : ℚ≥0) (hb : 0 < b) (s : Term V N) : Term V N :=
  union (somewhere (.annulus 0 b hb) s) (somewhere (.exact b) s)

/-- **Terms of $\mathcal{MS}_1[\mathbb N]$.** The terms of the fragment $\mathcal{MS}_1[\mathbb N]$
are the terms built from the variables by complement $\neg$, intersection $\sqcap$ and the
operators $\exists^{\le b}_{> 0}$ for natural numbers $b \ge 1$; they contain no nominal and no
other distance operator.

Source: [O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric
Spaces* (§2.1, p. 266, and §3, p. 271) (not read; unverified)][kutz2003metric]. -/
inductive IsMS₁Nat : Term V N → Prop
  /-- A variable is a term of the fragment. -/
  | var (p : V) : IsMS₁Nat (var p)
  /-- The complement of a term of the fragment is a term of the fragment. -/
  | compl {s : Term V N} : IsMS₁Nat s → IsMS₁Nat (compl s)
  /-- The intersection of two terms of the fragment is a term of the fragment. -/
  | inter {s t : Term V N} : IsMS₁Nat s → IsMS₁Nat t → IsMS₁Nat (inter s t)
  /-- The operator $\exists^{\le b}_{> 0}$, for a natural number $b \ge 1$, sends a term of the
  fragment to a term of the fragment. -/
  | somewhereWithin {s : Term V N} (b : ℕ) (hb : 1 ≤ b) :
      IsMS₁Nat s → IsMS₁Nat (somewhereWithin b (Nat.cast_pos'.mpr hb) s)

end Term

namespace Formula

variable {V : Type u} {N : Type v}

/-- **Formulas of $\mathcal{MS}_1[\mathbb N]$.** The formulas of the fragment
$\mathcal{MS}_1[\mathbb N]$ are the formulas built from the atoms $s \sqsubseteq t$, for terms $s$
and $t$ of the fragment, by negation $\neg$ and conjunction $\wedge$; they contain no nominal.

Source: [O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric
Spaces* (§3, p. 271) (not read; unverified)][kutz2003metric]. -/
inductive IsMS₁Nat : Formula V N → Prop
  /-- An inclusion between terms of the fragment is a formula of the fragment. -/
  | subset {s t : Term V N} : s.IsMS₁Nat → t.IsMS₁Nat → IsMS₁Nat (subset s t)
  /-- The negation of a formula of the fragment is a formula of the fragment. -/
  | neg {φ : Formula V N} : IsMS₁Nat φ → IsMS₁Nat (neg φ)
  /-- The conjunction of two formulas of the fragment is a formula of the fragment. -/
  | conj {φ ψ : Formula V N} : IsMS₁Nat φ → IsMS₁Nat ψ → IsMS₁Nat (conj φ ψ)

end Formula

end SpatialDistanceLogic
