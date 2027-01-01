/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Stages

/-!
# The Nisan–Wigderson seed list is computable in polynomial time

For constants $\alpha$, $D$ and a polynomial $p$, the map sending an input $x$ and a table $t$ to
the list of all outputs of the Nisan–Wigderson generator on the first $p(|x|)$ blocks of the greedy
design, `Cslib.Complexity.NisanWigderson.seedList`, is polynomial-time computable
(`isPolyTime_seedList`). With $n = |x|$ the seed length $d$ is at most
$D(\lfloor \log_2 n \rfloor + 1)$, so the $2^d \le (2(n + 1))^D$ seeds, the greedy scan over the
$2^d$ masks and the table lookups all take time polynomial in $n + |t|$.

The machine is assembled in `CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Stages` from
the loops of `CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Machine`; its value is
identified with the seed list through the reformulation on bit masks of
`CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Spec`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.2,
  Definition 16.16)][arora2007complexity]
* [S. Vadhan, *Pseudorandomness* (§7.4.2, Construction 7.23)][vadhan2012pseudorandomness]
-/

namespace Cslib.Complexity.NisanWigderson

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open SeedList

set_option autoImplicit false

-- The first component of a canonical pair of bit strings, read off its encoding.
private theorem unframe_fst (x t : List Bool) :
    unframeBits (field true false (bitEncode (x, t))) = x := by
  change unframeBits (field true false (delimit (bitEncode x) ++ bitEncode t)) = x
  simp [field_delimit, unframeBits_encode]

-- The second component of a canonical pair of bit strings, read off its encoding.
private theorem unframe_snd (x t : List Bool) :
    unframeBits (field false true (bitEncode (x, t))) = t := by
  change unframeBits (field false true (delimit (bitEncode x) ++ bitEncode t)) = t
  simp [field_delimit, unframeBits_encode]

open MetaMathlibExt.ComplexityTheory in
/-- **The seed list is computable in polynomial time.** For natural numbers $\alpha$, $D$ and a
polynomial $p$ with natural-number coefficients, the map sending a pair $(x, t)$ of bit strings to
the seed list of $x$ and the table $t$ (the outputs of the Nisan–Wigderson generator on all seeds
$z < 2^d$) is polynomial-time computable for the canonical bitstring encodings. -/
public theorem isPolyTime_seedList (α D : ℕ) (p : Polynomial ℕ) :
    IsPolyTime (fun xt : List Bool × List Bool => seedList α D p xt.1 xt.2) := by
  have hX : IsPolyTime fun s => unframeBits (field true false s) :=
    (polyField _ _).comp (polyBlocks _ _ _)
  have hT : IsPolyTime fun s => unframeBits (field false true s) :=
    (polyField _ _).comp (polyBlocks _ _ _)
  apply polyEncoded (polyOutU α D p hX hT)
  rintro ⟨x, t⟩
  simp only [unframe_fst, unframe_snd]
  exact outU_eq α D p x t

end Cslib.Complexity.NisanWigderson
