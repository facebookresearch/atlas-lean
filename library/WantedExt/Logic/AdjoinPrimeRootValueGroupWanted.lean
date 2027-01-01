/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Logic.AdjoinPrimeRootValueGroupWanted

/-- **Adjoining a $q$-th root without enlarging the value group.** Let $H$ be a field
with valuation ring $\mathcal O_v$ and residue field $Hv$, and let $q$ be a prime
distinct from $\operatorname{char}(Hv)$. Suppose that $a$ is not a $q$-th power in
$H$ and that $v(a)=q\,v(b)$ for some nonzero $b\in H$, in additive notation.
Then $a\ne 0$. If $K$ is an algebraic closure of $H$ and $\alpha\in K$ is a root
of $X^q-a$, there is a valuation $w$ on $H(\alpha)$ with
$\mathcal O_w\cap H=\mathcal O_v$. Every value attained by $w$ on a nonzero element
of $H(\alpha)$ is already attained by $w$ on a nonzero element of $H$.

Source: B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic
Logic* 90(2) (2025), 509–532, doi:10.1017/jsl.2023.73; locations in
arXiv:2210.12729v4, §3, Lemma 3.3. -/
theorem_wanted exists_valuationSubring_adjoin_prime_root
    {H : Type*} [Field H] (O : ValuationSubring H)
    {q : ℕ} (_hq : Nat.Prime q)
    (_hchar : q ≠ ringChar (IsLocalRing.ResidueField O))
    {a : H} (_ha : a ∉ Set.range (fun x : H => x ^ q))
    (_hval : ∃ b : H, b ≠ 0 ∧ O.valuation a = (O.valuation b) ^ q)
    {K : Type*} [Field K] [Algebra H K] [_closure : IsAlgClosure H K] :
    a ≠ 0 ∧
      ∀ α : K, α ^ q = algebraMap H K a →
        let L := IntermediateField.adjoin H ({α} : Set K)
        ∃ W : ValuationSubring L,
          (∀ x : H, algebraMap H L x ∈ W ↔ x ∈ O) ∧
            ∀ y : L, y ≠ 0 → ∃ x : H, x ≠ 0 ∧
              W.valuation y = W.valuation (algebraMap H L x)

end WantedExt.Logic.AdjoinPrimeRootValueGroupWanted
