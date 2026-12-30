/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.TheoryOfComputation.OneCounterNetDeterminization

/-!
# The determinization notions for one-counter nets are distinct

For one-counter nets, uniform determinizability implies ∀-determinizability, which implies
0-determinizability, which implies ∃-determinizability
(`MathlibExt.TheoryOfComputation.OneCounterNetDeterminization`). None of these implications can be
reversed: there are one-counter nets with one initial state that are ∃-determinizable but not
0-determinizable, 0-determinizable but not ∀-determinizable, and ∀-determinizable but not
uniformly determinizable.

## References

* S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, 33rd International Conference
  on Concurrency Theory (CONCUR 2022), LIPIcs 243, 2022, Article No. 18, pp. 18:1–18:23,
  https://doi.org/10.4230/LIPIcs.CONCUR.2022.18 (Lemma 2 and Appendix A.1).
-/

public section

set_option autoImplicit false

namespace Cslib.CounterNetsWanted

namespace CounterNet

/-- **An ∃-determinizable one-counter net need not be 0-determinizable.** Some one-counter net
with one initial state is ∃-determinizable but not 0-determinizable.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Lemma 2, p. 18:4, with its proof in
Appendix A.1, p. 18:18. -/
theorem_wanted exists_existsDeterminizable_not_zeroDeterminizable :
    ∃ (α Q : Type) (_ : Finite α) (_ : Finite Q) (A : CounterNet α Q 1),
      A.init.card = 1 ∧ A.ExistsDeterminizable ∧ ¬ A.ZeroDeterminizable

/-- **A 0-determinizable one-counter net need not be ∀-determinizable.** Some one-counter net
with one initial state is 0-determinizable but not ∀-determinizable.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Lemma 2, p. 18:4, with its proof in
Appendix A.1, p. 18:18. -/
theorem_wanted exists_zeroDeterminizable_not_forallDeterminizable :
    ∃ (α Q : Type) (_ : Finite α) (_ : Finite Q) (A : CounterNet α Q 1),
      A.init.card = 1 ∧ A.ZeroDeterminizable ∧ ¬ A.ForallDeterminizable

/-- **A ∀-determinizable one-counter net need not be uniformly determinizable.** Some one-counter
net with one initial state is ∀-determinizable but not uniformly determinizable.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Lemma 2, p. 18:4, with its proof in
Appendix A.1, p. 18:18. -/
theorem_wanted exists_forallDeterminizable_not_uniformlyDeterminizable :
    ∃ (α Q : Type) (_ : Finite α) (_ : Finite Q) (A : CounterNet α Q 1),
      A.init.card = 1 ∧ A.ForallDeterminizable ∧ ¬ A.UniformlyDeterminizable

end CounterNet

end Cslib.CounterNetsWanted
